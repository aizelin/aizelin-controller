(** Témoin de [ControllerE2E.ctl_step_binary] : un état initial concret qui en vérifie toutes les hypothèses (le théorème n'est
    donc pas vide), et exécution calculée du binaire depuis cet état, indépendante des preuves du compilateur.
    Disposition : binaire en 0, pile de 50 mots juste après, puis les 4 mots de [st] ; adresse de retour 4096 (hors mémoire).
    Piste [L = 10000], [U = 100], [D = 10]. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Byte coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import bedrock2.Syntax bedrock2.Memory bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array.
Require Import compiler.LowerPipeline compiler.Registers.
Require coqutil.Word.LittleEndianList.
Require Import riscv.Spec.Decode riscv.Platform.RiscvMachine.
From AizelinController Require Import Controller ControllerCode ControllerSize ControllerMachine ControllerE2E.
Local Open Scope Z_scope. Local Open Scope list_scope.

Local Notation word := (bits 32).
Local Notation words a ws := (array scalar32 (bits.of_Z 32 4) a ws).
Local Notation W z := (bits.of_Z 32 z).

Definition stack_lo0 : word := W 964.
Definition stack_hi0 : word := W 1164.
Definition st0 : word := W 1164.
Definition ret0 : word := W 4096.
Definition L0 : word := W 10000.
Definition U0 : word := W 100.
Definition D0 : word := W 10.

Definition word_bytes (ws : list word) : list byte := flat_map (fun w => LittleEndianList.le_split 4 (Zmod.unsigned w)) ws.
Definition mem0 (ws : list word) : mem32 :=
  map.of_list_word_at (W 0) (binary_ctl ++ repeat Byte.x00 200 ++ word_bytes ws).

Definition reg0 (r : Z) : word :=
  if r =? 1 then ret0 else if r =? 2 then stack_hi0 else if r =? 10 then st0 else
  if r =? 11 then L0 else if r =? 12 then U0 else if r =? 13 then D0 else W 0.
Definition regs0 : regs32 :=
  fold_right (fun k m => map.put m (Z.of_nat k) (reg0 (Z.of_nat k))) map.empty (seq 1 31).

(** État initial : position [x], vitesse [v], commande nominale [un], quatrième mot nul. *)
Definition init (x v un : Z) : RM :=
  {| getRegs := regs0;
     getPc := W 0;
     getNextPc := W 4;
     getMem := mem0 [W x; W v; W un; W 0];
     getXAddrs := map (fun k => W (Z.of_nat k)) (seq 0 964);
     getLog := [];
     getTrace := Some [] |}.

Lemma bytes_words (ws : list word) : forall (a : word) (m : mem32),
  ptsto_bytes a (word_bytes ws) m -> words a ws m.
Proof.
  induction ws as [|w ws IH]; intros a m H; [exact H|].
  unfold ptsto_bytes, word_bytes in H. cbn [flat_map] in H. fold (word_bytes ws) in H.
  seprewrite_in (@array_append' 32 _ mem32 _ byte) H.
  repeat apply (proj1 (sep_emp_True_r _ _)) in H.
  cbn [array]. eapply Proper_sep_impl1; [| |exact H].
  - intros m1 H1. unfold scalar32, truncated_word, truncated_scalar.
    assert (Hlen : Z.of_nat (length (LittleEndianList.le_split 4 (Zmod.unsigned w))) <= 2 ^ 32)
      by (rewrite LittleEndianList.length_le_split; lia).
    exact (proj1 (array1_iff_eq_of_list_word_at a _ Hlen m1) H1).
  - intros m2 H2. apply IH.
    replace (Zmod.add a (W 4)) with
      (Zmod.add a (Zmod.mul (W 1) (W (Z.of_nat (length (LittleEndianList.le_split 4 (Zmod.unsigned w))))))); [exact H2|].
    rewrite LittleEndianList.length_le_split. f_equal.
Qed.

(** Trois blocs d'octets contigus, séparés (listes quelconques : aucune n'est dépliée). *)
Lemma bytes3 (p q r : word) (a b c : list byte) (m : mem32) :
  q = Zmod.add p (Zmod.mul (W 1) (W (Z.of_nat (length a)))) ->
  r = Zmod.add q (Zmod.mul (W 1) (W (Z.of_nat (length b)))) ->
  ptsto_bytes p (a ++ b ++ c) m -> (ptsto_bytes p a * ptsto_bytes q b * ptsto_bytes r c)%sep m.
Proof.
  intros -> -> H. unfold ptsto_bytes in *.
  seprewrite_in (@array_append' 32 _ mem32 _ byte) H. seprewrite_in (@array_append' 32 _ mem32 _ byte) H.
  ecancel_assumption.
Qed.

Lemma init_mem (x v un : Z) :
  (ptsto_bytes (W 0) binary_ctl * mem_available stack_lo0 stack_hi0 * words st0 [W x; W v; W un; W 0] * emp True)%sep
    (getMem (init x v un)).
Proof.
  apply sep_emp_True_r. cbn [getMem init].
  set (ws := [W x; W v; W un; W 0]).
  assert (H : ptsto_bytes (W 0) (binary_ctl ++ repeat Byte.x00 200 ++ word_bytes ws) (mem0 ws)).
  { assert (Hlen : Z.of_nat (length (binary_ctl ++ repeat Byte.x00 200 ++ word_bytes ws)) <= 2 ^ 32).
    { rewrite !length_app, repeat_length, (proj1 binary_ctl_facts).
      change (length (word_bytes ws)) with 16%nat. lia. }
    exact (proj2 (array1_iff_eq_of_list_word_at (map := mem32) (W 0) _ Hlen _) eq_refl). }
  assert (H' : (ptsto_bytes (W 0) binary_ctl * ptsto_bytes stack_lo0 (repeat Byte.x00 200) *
                ptsto_bytes st0 (word_bytes ws))%sep (mem0 ws)).
  { apply bytes3; [| |exact H].
    - rewrite (proj1 binary_ctl_facts). reflexivity.
    - rewrite repeat_length. reflexivity. }
  eapply Proper_sep_impl1; [| |exact H'].
  - intros m1 H1. eapply Proper_sep_impl1; [reflexivity| |exact H1].
    intros m2 H2. exists (repeat Byte.x00 200). apply sep_emp_l. split; [reflexivity|exact H2].
  - intros m3 H3. apply bytes_words. exact H3.
Qed.

Lemma init_xaddrs (x v un : Z) : forall i, 0 <= i < Z.of_nat (length binary_ctl) ->
  In (Zmod.add (W 0) (W i)) (getXAddrs (init x v un)).
Proof.
  intros i Hi. rewrite (proj1 binary_ctl_facts) in Hi. cbn [getXAddrs init].
  apply in_map_iff. exists (Z.to_nat i). split; [|apply in_seq; lia].
  rewrite Z2Nat.id by lia. change (W 0) with (@Zmod.zero (2 ^ 32)). rewrite Zmod.add_0_l. reflexivity.
Qed.

Lemma init_regs : forall r, 0 < r < 32 -> exists w, map.get regs0 r = Some w.
Proof.
  intros r Hr.
  assert (C : forallb (fun k => match map.get regs0 (Z.of_nat k) with Some _ => true | None => false end) (seq 1 31) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in C. specialize (C (Z.to_nat r) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in C by lia. destruct (map.get regs0 r) as [w|]; [eauto|discriminate].
Qed.

(** Le théorème de bout en bout appliqué à [init] : toutes ses hypothèses sont satisfaites dès que l'état de départ est dans
    l'invariant. *)
Theorem ctl_step_binary_init (x v un : Z) :
  -2147483648 <= x < 2147483648 -> -2147483648 <= v < 2147483648 -> -2147483648 <= un < 2147483648 ->
  safe 10000 100 10 (x, v) ->
  exists (n : nat) (final : RM) (r : word),
    steps n (init x v un) = Some final /\
    getPc final = ret0 /\
    Zmod.signed r = Controller.filter 10000 100 10 (x, v) un /\
    (ptsto_bytes (W 0) binary_ctl * mem_available stack_lo0 stack_hi0 * words st0 [W x; W v; W un; r] * emp True)%sep
      (getMem final) /\
    (forall d, -10 <= d <= 10 ->
       let s' := plant (x, v) (Zmod.signed r) d in safe 10000 100 10 s' /\ in_track 10000 s').
Proof.
  intros Hx Hv Hun Hsafe.
  assert (S : forall z, -2147483648 <= z < 2147483648 -> Zmod.signed (W z) = z).
  { intros z Hz. apply Zmod.signed_of_Z_small. change (2 ^ 32) with 4294967296. change (Z.rem 4294967296 2) with 0. lia. }
  destruct (ctl_step_binary (init x v un) (W 0) stack_lo0 stack_hi0 ret0 st0 L0 U0 D0 (W x) (W v) (W un) (W 0) (emp True))
    as (n & final & r & Hs & Hpc & Hr & Hm & _ & _ & _ & Hsf).
  - apply init_mem.
  - apply init_xaddrs.
  - reflexivity.
  - rewrite (proj2 (proj2 binary_ctl_facts)). vm_compute. discriminate.
  - reflexivity.
  - rewrite (proj1 (proj2 binary_ctl_facts)). reflexivity.
  - reflexivity.
  - vm_compute. reflexivity.
  - reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - apply init_regs.
  - discriminate.
  - vm_compute. split; [discriminate|reflexivity].
  - vm_compute. discriminate.
  - vm_compute. split; discriminate.
  - vm_compute. discriminate.
  - unfold L0, U0, D0. rewrite !S by lia. exact Hsafe.
  - unfold L0, U0, D0 in Hr, Hsf. rewrite !S in Hr by lia. rewrite !S in Hsf by lia.
    exists n, final, r. auto.
Qed.

(** La garde intervient : près du mur droit et rapide, la nominale [+100] est remplacée par [-100]. *)
Theorem witness_backup : exists n final r,
  steps n (init 9000 400 100) = Some final /\ getPc final = ret0 /\ Zmod.signed r = -100 /\
  (ptsto_bytes (W 0) binary_ctl * mem_available stack_lo0 stack_hi0 * words st0 [W 9000; W 400; W 100; r] * emp True)%sep
    (getMem final).
Proof.
  destruct (ctl_step_binary_init 9000 400 100) as (n & final & r & Hs & Hpc & Hr & Hm & _); try lia.
  { vm_compute. split; discriminate. }
  exists n, final, r. auto.
Qed.

(** La garde n'intervient pas : au milieu, à l'arrêt, la nominale [37] est appliquée. *)
Theorem witness_nominal : exists n final r,
  steps n (init 5000 0 37) = Some final /\ getPc final = ret0 /\ Zmod.signed r = 37 /\
  (ptsto_bytes (W 0) binary_ctl * mem_available stack_lo0 stack_hi0 * words st0 [W 5000; W 0; W 37; r] * emp True)%sep
    (getMem final).
Proof.
  destruct (ctl_step_binary_init 5000 0 37) as (n & final & r & Hs & Hpc & Hr & Hm & _); try lia.
  { vm_compute. split; discriminate. }
  exists n, final, r. auto.
Qed.

(** * Contre-épreuve : exécution calculée du binaire (sans le théorème ni le compilateur prouvé) *)
Fixpoint run_to (ret : word) (fuel : nat) (m : RM) : option (nat * RM) :=
  if Zmod.eqb (getPc m) ret then Some (0%nat, m) else
  match fuel with
  | O => None
  | S f => match stepf m with
           | Some m1 => match run_to ret f m1 with Some (n, mf) => Some (S n, mf) | None => None end
           | None => None
           end
  end.

(** Nombre de pas et mot de sortie à [st + 12]. *)
Definition observe (m : RM) : option (nat * Z) :=
  match run_to ret0 1000 m with
  | Some (n, mf) => match load access_size.four (getMem mf) (Zmod.add st0 (W 12)) with
                    | Some r => Some (n, Zmod.signed r)
                    | None => None
                    end
  | None => None
  end.

Example run_backup : observe (init 9000 400 100) = Some (283%nat, -100).
Proof. vm_compute. reflexivity. Qed.
Example run_nominal : observe (init 5000 0 37) = Some (244%nat, 37).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions ctl_step_binary_init.
