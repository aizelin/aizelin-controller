(** Témoin et contre-épreuve des théorèmes en boucle fermée de [ControllerLoop], sur la piste [L = 10000], [U = 100], [D = 10].
    Témoin : un état au reset concret ([init_loop boot_bytes]) vérifie toutes les hypothèses, et un environnement concret
    ([sim]) enchaîne des pas [cstep] depuis cet état.  Contre-épreuve : avec une amorce qui copie la commande nominale dans
    l'actionneur sans appeler [ctl_step] ([bad_bytes]), le même environnement fait sortir le chariot de la piste. *)
From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
Require Import coqutil.Byte coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import bedrock2.Syntax bedrock2.Memory bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array.
Require Import compiler.Pipeline compiler.LowerPipeline compiler.Registers.
Require Import riscv.Spec.Decode riscv.Platform.RiscvMachine riscv.Utility.InstructionCoercions riscv.Utility.Encode.
From AizelinController Require Import Controller ControllerCode ControllerBoot ControllerSize ControllerMachine ControllerE2E
  ControllerWitness ControllerLoop.
Local Open Scope Z_scope. Local Open Scope list_scope.

Local Notation word := (bits 32).
Local Notation words a ws := (array scalar32 (bits.of_Z 32 4) a ws).
Local Notation W z := (bits.of_Z 32 z).
Local Notation load4 m a := (coqutil.Map.Memory.load_Z m a 4).

(** * État au reset *)
(** Amorce, [ctl_step], pile de 64 mots, capteur et actionneur, [strobe] = 0, paramètres. *)
Definition image (boot : list byte) (x v un : Z) : mem32 :=
  map.of_list_word_at (W 0)
    (boot ++ binary_ctl ++ repeat Byte.x00 256 ++ word_bytes [W x; W v; W un; W 0] ++ word_bytes [W 0] ++ word_bytes [L0; U0; D0]).

Definition regs_zero : regs32 := fold_right (fun k m => map.put m (Z.of_nat k) (W 0)) map.empty (seq 1 31).

(** [pc] = 0, registres nuls, octets 0 à 1007 exécutables. *)
Definition init_loop (boot : list byte) (x v un : Z) : RM :=
  {| getRegs := regs_zero;
     getPc := W 0;
     getNextPc := W 4;
     getMem := image boot x v un;
     getXAddrs := map (fun k => W (Z.of_nat k)) (seq 0 1008);
     getLog := [];
     getTrace := Some [] |}.

Lemma bytes6 (p0 p1 p2 p3 p4 p5 : word) (a b c d e f : list byte) (m : mem32) :
  p1 = Zmod.add p0 (Zmod.mul (W 1) (W (Z.of_nat (length a)))) ->
  p2 = Zmod.add p1 (Zmod.mul (W 1) (W (Z.of_nat (length b)))) ->
  p3 = Zmod.add p2 (Zmod.mul (W 1) (W (Z.of_nat (length c)))) ->
  p4 = Zmod.add p3 (Zmod.mul (W 1) (W (Z.of_nat (length d)))) ->
  p5 = Zmod.add p4 (Zmod.mul (W 1) (W (Z.of_nat (length e)))) ->
  ptsto_bytes p0 (a ++ b ++ c ++ d ++ e ++ f) m ->
  (ptsto_bytes p0 a * ptsto_bytes p1 b * ptsto_bytes p2 c * ptsto_bytes p3 d * ptsto_bytes p4 e * ptsto_bytes p5 f)%sep m.
Proof.
  intros -> -> -> -> -> H. unfold ptsto_bytes in *.
  do 5 seprewrite_in (@array_append' 32 _ mem32 _ byte) H.
  ecancel_assumption.
Qed.

Lemma stack_bytes : Lift1Prop.impl1 (ptsto_bytes (mem := mem32) (W 1008) (repeat Byte.x00 256)) (mem_available (W 1008) (W 1264)).
Proof. intros m H. exists (repeat Byte.x00 256). apply sep_emp_l. split; [reflexivity|exact H]. Qed.

Lemma words_of_bytes (a : word) (ws : list word) : Lift1Prop.impl1 (ptsto_bytes (mem := mem32) a (word_bytes ws)) (words a ws).
Proof. intros m. apply bytes_words. Qed.

Lemma scalar_of_bytes (a w : word) : Lift1Prop.impl1 (ptsto_bytes (mem := mem32) a (word_bytes [w])) (scalar32 a w).
Proof. intros m H. apply bytes_words in H. cbn [array] in H. exact (proj1 (sep_emp_True_r _ _) H). Qed.

Lemma image_inv (x v un : Z) : MemInv (W 0) (W x) (W v) (W un) (W 0) L0 U0 D0 (image boot_bytes x v un).
Proof.
  set (all := boot_bytes ++ binary_ctl ++ repeat Byte.x00 256 ++ word_bytes [W x; W v; W un; W 0] ++ word_bytes [W 0] ++
              word_bytes [L0; U0; D0]).
  assert (Hlen : Z.of_nat (length all) <= 2 ^ 32).
  { unfold all. rewrite !length_app, repeat_length, (proj1 binary_ctl_facts).
    change (length boot_bytes) with 44%nat. change (length (word_bytes [W x; W v; W un; W 0])) with 16%nat.
    change (length (word_bytes [W 0])) with 4%nat. change (length (word_bytes [L0; U0; D0])) with 12%nat. lia. }
  assert (H : ptsto_bytes (W 0) all (image boot_bytes x v un))
    by exact (proj2 (array1_iff_eq_of_list_word_at (map := mem32) (W 0) _ Hlen _) eq_refl).
  assert (H' : (ptsto_bytes (W 0) boot_bytes * ptsto_bytes (W 44) binary_ctl * ptsto_bytes (W 1008) (repeat Byte.x00 256) *
                ptsto_bytes (W 1264) (word_bytes [W x; W v; W un; W 0]) * ptsto_bytes (W 1280) (word_bytes [W 0]) *
                ptsto_bytes (W 1284) (word_bytes [L0; U0; D0]))%sep (image boot_bytes x v un)).
  { apply bytes6; [| | | | |exact H].
    - reflexivity.
    - rewrite (proj1 binary_ctl_facts). reflexivity.
    - rewrite repeat_length. reflexivity.
    - reflexivity.
    - reflexivity. }
  assert (H'' : (ptsto_bytes (W 0) boot_bytes * ptsto_bytes (W 44) binary_ctl * mem_available (W 1008) (W 1264) *
                 words (W 1264) [W x; W v; W un; W 0] * scalar32 (W 1280) (W 0) * words (W 1284) [L0; U0; D0])%sep
                (image boot_bytes x v un)).
  { eapply Proper_sep_impl1; [| |exact H'].
    - eapply Proper_sep_impl1; [|apply scalar_of_bytes].
      eapply Proper_sep_impl1; [|apply words_of_bytes].
      eapply Proper_sep_impl1; [reflexivity|apply stack_bytes].
    - apply words_of_bytes. }
  unfold MemInv, Img. ecancel_assumption.
Qed.

Lemma regs_zero_defined : forall r, 0 < r < 32 -> exists w, map.get regs_zero r = Some w.
Proof.
  intros r Hr.
  assert (C : forallb (fun k => match map.get regs_zero (Z.of_nat k) with Some _ => true | None => false end) (seq 1 31) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in C. specialize (C (Z.to_nat r) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in C by lia. destruct (map.get regs_zero r) as [w|]; [eauto|discriminate].
Qed.

Lemma init_reset (x v un : Z) : reset_state L0 U0 D0 (W x) (W v) (W un) (init_loop boot_bytes x v un).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact regs_zero_defined|].
  split; [|split; [discriminate|exists (W 0); exact (image_inv x v un)] ].
  intros i Hi. cbn [getXAddrs init_loop]. apply in_map_iff. exists (Z.to_nat i).
  split; [rewrite Z2Nat.id by lia; reflexivity|apply in_seq; lia].
Qed.

(** * Hypothèses des théorèmes *)
Lemma cfg_D : 0 <= Zmod.signed D0 < Zmod.signed U0.
Proof. vm_compute. split; [discriminate|reflexivity]. Qed.
Lemma cfg_U : Zmod.signed U0 <= 8191.
Proof. vm_compute. discriminate. Qed.
Lemma cfg_L : 0 <= Zmod.signed L0 <= 32767.
Proof. vm_compute. split; discriminate. Qed.
Lemma cfg_room : 2 * margin (Zmod.signed U0) (Zmod.signed D0) <= Zmod.signed L0.
Proof. vm_compute. discriminate. Qed.

(** Départ au repos en 9800, près du mur droit, commande nominale +100 vers ce mur. *)
Definition s0 : Z * Z := (9800, 0).
Lemma s0_signed : (Zmod.signed (W 9800), Zmod.signed (W 0)) = s0.
Proof. vm_compute. reflexivity. Qed.
Lemma s0_safe : safe (Zmod.signed L0) (Zmod.signed U0) (Zmod.signed D0) (Zmod.signed (W 9800), Zmod.signed (W 0)).
Proof. vm_compute. split; discriminate. Qed.

(** Les deux théorèmes appliqués à l'état concret : toutes leurs hypothèses sont satisfaites. *)
Theorem witness_loop_safe (m : RM) (s : Z * Z) :
  reach D0 (init_loop boot_bytes 9800 0 100, s0) (m, s) ->
  safe 10000 100 10 s /\ in_track 10000 s /\ stepf m <> None.
Proof.
  rewrite <- s0_signed. intros H.
  destruct (loop_safe L0 U0 D0 cfg_D cfg_U cfg_L cfg_room (W 9800) (W 0) (W 100) _ m s (init_reset 9800 0 100) s0_safe H)
    as (Hs & Ht & Hf & _).
  split; [exact Hs|]. split; [exact Ht|exact Hf].
Qed.

Theorem witness_loop_progress (m : RM) (s : Z * Z) :
  reach D0 (init_loop boot_bytes 9800 0 100, s0) (m, s) -> exists n m', steps n m = Some m' /\ strobeZ m' = Some 1.
Proof.
  rewrite <- s0_signed.
  exact (loop_progress L0 U0 D0 cfg_D cfg_U cfg_L cfg_room (W 9800) (W 0) (W 100) _ m s (init_reset 9800 0 100) s0_safe).
Qed.

Theorem witness_loop_follows_model (l : list (Z * word)) : Forall (fun p => -10 <= fst p <= 10) l ->
  exists m, reach D0 (init_loop boot_bytes 9800 0 100, s0) (m, drive L0 U0 D0 s0 (W 100) l).
Proof.
  intros Hl. rewrite <- s0_signed.
  exact (loop_follows_model L0 U0 D0 cfg_D cfg_U cfg_L cfg_room (W 9800) (W 0) (W 100) _ l (init_reset 9800 0 100) s0_safe Hl).
Qed.

(** * Environnement concret *)
(** Le processeur avance jusqu'à la publication ([strobe] = 1). *)
Definition published (m : RM) : bool := match strobeZ m with Some z => z =? 1 | None => false end.
Fixpoint to_wait (fuel : nat) (m : RM) : option RM :=
  if published m then Some m else
  match fuel with
  | O => None
  | S f => match stepf m with Some m1 => to_wait f m1 | None => None end
  end.

(** Pas d'environnement : la commande lue à [act_a] déplace le chariot avec la perturbation [d], puis la mesure et la
    nominale [un'] sont écrites. *)
Definition env_step (d : Z) (un' : word) (m : RM) (s : Z * Z) : option (RM * (Z * Z)) :=
  match load4 (getMem m) (W act_a) with
  | Some z => let s' := plant s (Zmod.signed (W z)) d in
              match env_write (getMem m) (W (fst s')) (W (snd s')) un' with
              | Some mem' => Some (withMem mem' m, s')
              | None => None
              end
  | None => None
  end.

Fixpoint sim (l : list (Z * word)) (m : RM) (s : Z * Z) : option (RM * (Z * Z)) :=
  match l with
  | [] => Some (m, s)
  | (d, un') :: rest =>
      match to_wait 1000 m with
      | Some m1 => match env_step d un' m1 s with Some (m2, s2) => sim rest m2 s2 | None => None end
      | None => None
      end
  end.

Lemma to_wait_reach (c0 : RM * (Z * Z)) (fuel : nat) : forall m m' s,
  to_wait fuel m = Some m' -> reach D0 c0 (m, s) -> reach D0 c0 (m', s) /\ strobeZ m' = Some 1.
Proof.
  assert (P : forall m, published m = true -> strobeZ m = Some 1).
  { intros m H. unfold published in H. destruct (strobeZ m) as [z|]; [|discriminate]. apply Z.eqb_eq in H. congruence. }
  induction fuel as [|f IH]; intros m m' s H Hc; cbn [to_wait] in H; destruct (published m) eqn:E.
  - inversion H; subst. split; [exact Hc|exact (P _ E)].
  - discriminate H.
  - inversion H; subst. split; [exact Hc|exact (P _ E)].
  - destruct (stepf m) as [m1|] eqn:F; [|discriminate H].
    exact (IH _ _ _ H (reach_step _ _ _ _ Hc (cstep_cpu _ _ _ _ F))).
Qed.

Lemma sim_reach (c0 : RM * (Z * Z)) (l : list (Z * word)) : Forall (fun p => -10 <= fst p <= 10) l -> forall m s c,
  sim l m s = Some c -> reach D0 c0 (m, s) -> reach D0 c0 c.
Proof.
  induction 1 as [|[d un'] rest Hd _ IH]; intros m s c H Hc; cbn [sim] in H.
  - inversion H; subst. exact Hc.
  - destruct (to_wait 1000 m) as [m1|] eqn:Ew; [|discriminate H].
    destruct (to_wait_reach _ _ _ _ _ Ew Hc) as [Hc1 Hs].
    unfold env_step in H. destruct (load4 (getMem m1) (W act_a)) as [z|] eqn:Ea; [|discriminate H].
    cbv zeta in H.
    destruct (env_write (getMem m1) (W (fst (plant s (Zmod.signed (W z)) d))) (W (snd (plant s (Zmod.signed (W z)) d))) un')
      as [mem'|] eqn:Em; [|discriminate H].
    exact (IH _ _ _ H (reach_step _ _ _ _ Hc1 (cstep_env D0 m1 s z d un' mem' Hs Ea Hd Em))).
Qed.

(** Deux publications, perturbation maximale vers le mur, nominale +100. *)
Definition env2 : list (Z * word) := [(10, W 100); (10, W 100)].
Lemma env2_admissible : Forall (fun p => -10 <= fst p <= 10) env2.
Proof. repeat constructor; cbn; lia. Qed.

Definition run (boot : list byte) : option (Z * Z) := option_map snd (sim env2 (init_loop boot 9800 0 100) s0).

Lemma run_reach (boot : list byte) (s : Z * Z) : run boot = Some s -> exists m, reach D0 (init_loop boot 9800 0 100, s0) (m, s).
Proof.
  unfold run. intros H.
  destruct (sim env2 (init_loop boot 9800 0 100) s0) as [ [m s1] |] eqn:E; [|discriminate H].
  cbn in H. inversion H; subst. exists m.
  exact (sim_reach _ _ env2_admissible _ _ _ E (reach_refl _ _)).
Qed.

(** Avec l'amorce réelle, le chariot reste sur la piste : la commande nominale est appliquée au premier pas, remplacée au
    second ; l'état obtenu est celui du modèle ([drive]). *)
Example run_good : run boot_bytes = Some (drive L0 U0 D0 s0 (W 100) env2).
Proof. vm_compute. reflexivity. Qed.
Example env2_model : drive L0 U0 D0 s0 (W 100) env2 = (9930, 20).
Proof. vm_compute. reflexivity. Qed.

Theorem witness_env : exists m s, reach D0 (init_loop boot_bytes 9800 0 100, s0) (m, s) /\ s <> s0 /\ in_track 10000 s.
Proof.
  destruct (run_reach _ _ run_good) as [m Hm]. exists m, (drive L0 U0 D0 s0 (W 100) env2).
  split; [exact Hm|]. split; [vm_compute; discriminate|]. exact (proj1 (proj2 (witness_loop_safe _ _ Hm))).
Qed.

(** * Contre-épreuve : amorce fautive *)
(** [boot_instrs] avec les instructions 16 et 20 changées : la nominale est copiée dans l'actionneur, sans appel à [ctl_step]. *)
Definition bad_instrs : list Instruction :=
  [ IInstruction (Addi 2 0 1264);
    IInstruction (Addi 10 0 1264);
    IInstruction (Lw 11 0 1284);
    IInstruction (Lw 12 0 1288);
    IInstruction (Lw 5 0 1272);        (* 16 : t0 := nominale *)
    IInstruction (Sw 0 5 1276);        (* 20 : actionneur := t0 *)
    IInstruction (Addi 5 0 1);
    IInstruction (Sw 0 5 1280);
    IInstruction (Lw 5 0 1280);
    IInstruction (Bne 5 0 (-4));
    IInstruction (Jal 0 (-36)) ].
Definition bad_bytes : list byte := instrencode bad_instrs.

Example run_bad : run bad_bytes = Some (10130, 220).
Proof. vm_compute. reflexivity. Qed.

Theorem bad_boot_leaves_track : exists m s, reach D0 (init_loop bad_bytes 9800 0 100, s0) (m, s) /\ ~ in_track 10000 s.
Proof.
  destruct (run_reach _ _ run_bad) as [m Hm]. exists m, (10130, 220).
  split; [exact Hm|]. unfold in_track; cbn [fst]. lia.
Qed.

(** La conclusion de sûreté est donc fausse pour cette amorce. *)
Corollary bad_boot_unsafe :
  ~ (forall m s, reach D0 (init_loop bad_bytes 9800 0 100, s0) (m, s) -> in_track 10000 s).
Proof. intros H. destruct bad_boot_leaves_track as (m & s & Hr & Hn). exact (Hn (H m s Hr)). Qed.

Definition witness_theorems :=
  (witness_loop_safe, witness_loop_progress, witness_loop_follows_model, witness_env, bad_boot_leaves_track, bad_boot_unsafe).
Print Assumptions witness_theorems.
