(** Boucle et démarrage : l'amorce de src/ControllerBoot.v et le binaire de [ctl_step], depuis le reset, en boucle fermée avec le
    chariot.  Environnement : [cstep] ; état initial : [reset_state] ; invariant : [InvAt].
    Théorèmes : [loop_safe] (à toute étape atteinte), [loop_progress], [loop_follows_model]. *)
From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
Require Import coqutil.Byte coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord.
Require Import coqutil.Map.Memory coqutil.Word.LittleEndianList coqutil.Word.Bitwidth coqutil.Word.Properties.
From Stdlib Require Import Zmod.Bits.
Require Import bedrock2.Syntax bedrock2.Memory bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array.
Require Import compiler.Pipeline compiler.LowerPipeline compiler.Registers.
Require Import riscv.Spec.Decode riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.InstructionCoercions riscv.Utility.Encode.
Require Import riscv.Platform.RiscvMachine riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Spec.Machine riscv.Spec.LeakageOfInstr.
From AizelinController Require Import Controller ControllerCode ControllerBoot CtlStep ControllerSize ControllerMachine
  ControllerE2E ControllerFrame.
Local Open Scope Z_scope. Local Open Scope list_scope.

Local Notation word := (bits 32).
Local Notation W z := (bits.of_Z 32 z).
Local Notation words a ws := (array scalar32 (bits.of_Z 32 4) a ws).
Local Notation load4 m a := (coqutil.Map.Memory.load_Z m a 4).

(** Écriture d'un mot en mémoire. *)
Definition store4 (m : mem32) (a w : word) : option mem32 :=
  coqutil.Map.Memory.store_bytes m a (le_split 4 (Zmod.unsigned w)).

(** * Mémoire *)
Definition boot_bytes : list byte := instrencode boot_instrs.
Definition boot_map : mem32 := map.of_list_word_at (W 0) boot_bytes.

(** Code, pile, bloc d'entrées-sorties (capteur [x], [v], [un] ; actionneur [u] ; [strobe] = [s]) et paramètres. *)
Definition Img (x v un u L U D : word) : mem32 -> Prop :=
  (ptsto_bytes (W 0) boot_bytes * ptsto_bytes (W 44) binary_ctl * mem_available (W 1008) (W 1264) *
   words (W 1264) [x; v; un; u] * words (W 1284) [L; U; D])%sep.
Definition MemInv (s x v un u L U D : word) (m : mem32) : Prop := (scalar32 (W 1280) s * Img x v un u L U D)%sep m.

Lemma scalar_map (a w : word) (m : mem32) : scalar32 a w m -> m = map.of_list_word_at a (le_split 4 (Zmod.unsigned w)).
Proof. intros H. symmetry. exact H. Qed.

Lemma map_scalar (a w : word) : scalar32 a w (map.of_list_word_at (map := mem32) a (le_split 4 (Zmod.unsigned w))).
Proof. exact eq_refl. Qed.

Lemma load_extends (m1 m : mem32) (a : word) n z :
  (forall k b, map.get m1 k = Some b -> map.get m k = Some b) ->
  coqutil.Map.Memory.load_Z m1 a n = Some z -> coqutil.Map.Memory.load_Z m a n = Some z.
Proof.
  intros He H. apply (load_Z_frame m) in H.
  replace (map.putmany m m1) with m in H; [exact H|].
  apply map.map_ext. intros k. rewrite map.get_putmany_dec.
  destruct (map.get m1 k) as [b|] eqn:E; [exact (He _ _ E)|reflexivity].
Qed.

Lemma sep_extends (m1 m : mem32) (P R : mem32 -> Prop) :
  (forall m', P m' -> m' = m1) -> (P * R)%sep m -> forall k b, map.get m1 k = Some b -> map.get m k = Some b.
Proof.
  intros HP (mp & mr & [-> Hd] & H1 & H2) k b Hk. apply HP in H1. subst mp.
  rewrite map.get_putmany_dec. destruct (map.get mr k) as [b'|] eqn:E; [|exact Hk].
  exfalso. exact (Hd k b b' Hk E).
Qed.

Lemma sep_load (a w : word) (R : mem32 -> Prop) (m : mem32) :
  (scalar32 a w * R)%sep m -> load4 m a = Some (Zmod.unsigned w).
Proof.
  intros H. eapply load_extends.
  - exact (sep_extends _ _ _ _ (scalar_map a w) H).
  - unfold coqutil.Map.Memory.load_Z.
    rewrite load_bytes_bytes_at by (rewrite ?length_le_split; lia).
    rewrite le_combine_split. f_equal. apply Z.mod_small.
    pose proof (bits.unsigned_range w ltac:(lia)). exact H0.
Qed.

Lemma sep_store (a w0 w : word) (R : mem32 -> Prop) (m : mem32) :
  (scalar32 a w0 * R)%sep m -> exists m', store4 m a w = Some m' /\ (scalar32 a w * R)%sep m'.
Proof.
  intros H. pose proof (sep_load _ _ _ _ H) as Hl.
  destruct H as (mp & mr & [-> Hd] & H1 & H2). apply scalar_map in H1. subst mp.
  set (old := le_split 4 (Zmod.unsigned w0)) in *. set (new := le_split 4 (Zmod.unsigned w)).
  assert (Hdom : forall k, map.get (map.of_list_word_at (map := mem32) a old) k = None <->
                           map.get (map.of_list_word_at (map := mem32) a new) k = None).
  { intros k. rewrite !map.get_of_list_word_at; try exact _; try lia. rewrite !nth_error_None.
    unfold old, new. rewrite !length_le_split. reflexivity. }
  assert (Hd' : map.disjoint (map.of_list_word_at (map := mem32) a new) mr).
  { intros k v1 v2 G1 G2. destruct (map.get (map.of_list_word_at (map := mem32) a old) k) as [b|] eqn:G.
    - exact (Hd k b v2 G G2).
    - apply Hdom in G. congruence. }
  exists (map.putmany (map.of_list_word_at a new) mr). split.
  - unfold store4, coqutil.Map.Memory.store_bytes. fold new.
    unfold coqutil.Map.Memory.load_Z in Hl.
    destruct (coqutil.Map.Memory.load_bytes (map.putmany (map.of_list_word_at a old) mr) a 4) as [bs|] eqn:E; [|discriminate].
    replace (length new) with 4%nat by (unfold new; rewrite length_le_split; reflexivity).
    rewrite E. f_equal. unfold coqutil.Map.Memory.unchecked_store_bytes. apply map.map_ext. intros k.
    rewrite !map.get_putmany_dec.
    destruct (map.get (map.of_list_word_at (map := mem32) a new) k) as [b|] eqn:G.
    + destruct (map.get mr k) as [b'|] eqn:G2; [|reflexivity]. exfalso. exact (Hd' k b b' G G2).
    + apply Hdom in G. rewrite G. destruct (map.get mr k); reflexivity.
  - exists (map.of_list_word_at a new), mr. split; [split; [reflexivity|exact Hd']|]. split; [apply map_scalar|exact H2].
Qed.

Lemma words3 (a w0 w1 w2 : word) :
  Lift1Prop.iff1 (words a [w0; w1; w2] : mem32 -> Prop)
    (sep (scalar32 a w0) (sep (scalar32 (Zmod.add a (W 4)) w1) (scalar32 (Zmod.add a (W 8)) w2))).
Proof. rewrite !array_cons, array_nil. rewrite !addr_add. cbn [Z.add Pos.add]. rewrite sep_emp_True_r. reflexivity. Qed.

(** Les mots du bloc, lus un par un. *)
Lemma img_words (s x v un u L U D : word) (m : mem32) : MemInv s x v un u L U D m ->
  (scalar32 (W 1280) s * (scalar32 (W 1264) x * scalar32 (W 1268) v * scalar32 (W 1272) un * scalar32 (W 1276) u) *
   (scalar32 (W 1284) L * scalar32 (W 1288) U * scalar32 (W 1292) D) *
   (ptsto_bytes (W 0) boot_bytes * ptsto_bytes (W 44) binary_ctl * mem_available (W 1008) (W 1264)))%sep m.
Proof.
  unfold MemInv, Img. intros H. seprewrite_in (words4 (mem := mem32)) H. seprewrite_in words3 H.
  change (Zmod.add (W 1264) (W 4)) with (W 1268) in H. change (Zmod.add (W 1264) (W 8)) with (W 1272) in H.
  change (Zmod.add (W 1264) (W 12)) with (W 1276) in H. change (Zmod.add (W 1284) (W 4)) with (W 1288) in H.
  change (Zmod.add (W 1284) (W 8)) with (W 1292) in H. ecancel_assumption.
Qed.

Ltac from_img H := apply img_words in H; eapply sep_load; ecancel_assumption.

Lemma inv_strobe s x v un u L U D m : MemInv s x v un u L U D m -> load4 m (W 1280) = Some (Zmod.unsigned s).
Proof. intros H. from_img H. Qed.
Lemma inv_un s x v un u L U D m : MemInv s x v un u L U D m -> load4 m (W 1272) = Some (Zmod.unsigned un).
Proof. intros H. from_img H. Qed.
Lemma inv_u s x v un u L U D m : MemInv s x v un u L U D m -> load4 m (W 1276) = Some (Zmod.unsigned u).
Proof. intros H. from_img H. Qed.
Lemma inv_L s x v un u L U D m : MemInv s x v un u L U D m -> load4 m (W 1284) = Some (Zmod.unsigned L).
Proof. intros H. from_img H. Qed.
Lemma inv_U s x v un u L U D m : MemInv s x v un u L U D m -> load4 m (W 1288) = Some (Zmod.unsigned U).
Proof. intros H. from_img H. Qed.
Lemma inv_D s x v un u L U D m : MemInv s x v un u L U D m -> load4 m (W 1292) = Some (Zmod.unsigned D).
Proof. intros H. from_img H. Qed.

Lemma inv_code s x v un u L U D m : MemInv s x v un u L U D m -> forall k b, map.get boot_map k = Some b -> map.get m k = Some b.
Proof.
  intros H. unfold MemInv, Img in H.
  assert (H' : exists R, (ptsto_bytes (W 0) boot_bytes * R)%sep m) by (eexists; ecancel_assumption).
  destruct H' as [R H']. refine (sep_extends _ _ _ _ _ H').
  intros m' Hm. apply bytes_map; [vm_compute; discriminate|exact Hm].
Qed.

(** Publication : le programme écrit [strobe]. *)
Lemma inv_publish s x v un u L U D m s' : MemInv s x v un u L U D m ->
  exists m', store4 m (W 1280) s' = Some m' /\ MemInv s' x v un u L U D m'.
Proof. exact (sep_store (W 1280) s s' _ m). Qed.

(** Écriture de l'environnement : la mesure suivante, puis [strobe] à 0. *)
Definition env_write (m : mem32) (x v un : word) : option mem32 :=
  match store4 m (W 1264) x with Some m1 =>
  match store4 m1 (W 1268) v with Some m2 =>
  match store4 m2 (W 1272) un with Some m3 => store4 m3 (W 1280) (W 0)
  | None => None end | None => None end | None => None end.

Lemma inv_env s x v un u L U D m x' v' un' : MemInv s x v un u L U D m ->
  exists m', env_write m x' v' un' = Some m' /\ MemInv (W 0) x' v' un' u L U D m'.
Proof.
  intros H. apply img_words in H.
  assert (H1 : exists R, (scalar32 (W 1264) x * R)%sep m) by (eexists; ecancel_assumption).
  clear -H.
  match type of H with ?P m =>
    assert (Hx : (scalar32 (W 1264) x * (scalar32 (W 1268) v * scalar32 (W 1272) un * scalar32 (W 1276) u * scalar32 (W 1280) s *
       scalar32 (W 1284) L * scalar32 (W 1288) U * scalar32 (W 1292) D * ptsto_bytes (W 0) boot_bytes *
       ptsto_bytes (W 44) binary_ctl * mem_available (W 1008) (W 1264)))%sep m) by ecancel_assumption
  end.
  clear H. destruct (sep_store _ _ x' _ _ Hx) as (m1 & E1 & H1).
  assert (Hv : (scalar32 (W 1268) v * (scalar32 (W 1264) x' * scalar32 (W 1272) un * scalar32 (W 1276) u * scalar32 (W 1280) s *
       scalar32 (W 1284) L * scalar32 (W 1288) U * scalar32 (W 1292) D * ptsto_bytes (W 0) boot_bytes *
       ptsto_bytes (W 44) binary_ctl * mem_available (W 1008) (W 1264)))%sep m1) by ecancel_assumption.
  destruct (sep_store _ _ v' _ _ Hv) as (m2 & E2 & H2).
  assert (Hu : (scalar32 (W 1272) un * (scalar32 (W 1264) x' * scalar32 (W 1268) v' * scalar32 (W 1276) u * scalar32 (W 1280) s *
       scalar32 (W 1284) L * scalar32 (W 1288) U * scalar32 (W 1292) D * ptsto_bytes (W 0) boot_bytes *
       ptsto_bytes (W 44) binary_ctl * mem_available (W 1008) (W 1264)))%sep m2) by ecancel_assumption.
  destruct (sep_store _ _ un' _ _ Hu) as (m3 & E3 & H3).
  assert (Hs : (scalar32 (W 1280) s * (scalar32 (W 1264) x' * scalar32 (W 1268) v' * scalar32 (W 1272) un' * scalar32 (W 1276) u *
       scalar32 (W 1284) L * scalar32 (W 1288) U * scalar32 (W 1292) D * ptsto_bytes (W 0) boot_bytes *
       ptsto_bytes (W 44) binary_ctl * mem_available (W 1008) (W 1264)))%sep m3) by ecancel_assumption.
  destruct (sep_store _ _ (W 0) _ _ Hs) as (m4 & E4 & H4).
  exists m4. split; [unfold env_write; rewrite E1, E2, E3; exact E4|].
  unfold MemInv, Img. seprewrite (words4 (mem := mem32)). seprewrite words3.
  change (Zmod.add (W 1264) (W 4)) with (W 1268). change (Zmod.add (W 1264) (W 8)) with (W 1272).
  change (Zmod.add (W 1264) (W 12)) with (W 1276). change (Zmod.add (W 1284) (W 4)) with (W 1288).
  change (Zmod.add (W 1284) (W 8)) with (W 1292). ecancel_assumption.
Qed.

(** * Instructions de l'amorce *)
Definition FetchAt (mem : mem32) (xa : XAddrs) (pc : word) (i : Instruction) : Prop :=
  isXAddr4B pc xa = true /\ exists z, load4 mem pc = Some z /\ decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ 32) z)) = i.

Lemma xaddr1 (a : word) (xa : XAddrs) : In a xa -> isXAddr1B a xa = true.
Proof.
  intros H. unfold isXAddr1B. destruct (find (Zmod.eqb a) xa) eqn:E; [reflexivity|].
  pose proof (find_none _ _ E a H) as F. rewrite Zmod.eqb_refl in F. discriminate.
Qed.

Definition XCode (xa : XAddrs) : Prop := forall i, 0 <= i < 1008 -> In (W i) xa.

Definition boot_fetch (k : Z) : option Instruction :=
  match load4 boot_map (W k) with Some z => Some (decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ 32) z))) | None => None end.

Lemma fetch (mem : mem32) (xa : XAddrs) (k : Z) (i : Instruction) :
  (forall a b, map.get boot_map a = Some b -> map.get mem a = Some b) -> XCode xa -> 0 <= k <= 40 ->
  boot_fetch k = Some i -> FetchAt mem xa (W k) i.
Proof.
  intros He Hx Hk H. unfold boot_fetch in H.
  destruct (load4 boot_map (W k)) as [z|] eqn:Hl; [|discriminate H].
  assert (Hd : decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ 32) z)) = i) by congruence.
  split.
  - unfold isXAddr4B.
    assert (A : forall j, 0 <= j < 4 -> isXAddr1B (Zmod.add (W k) (W j)) xa = true).
    { intros j Hj. apply xaddr1. rewrite <- Zmod.of_Z_add. apply Hx. lia. }
    change (@Zmod.one (2 ^ 32)) with (W 1) in *.
    replace (isXAddr1B (W k) xa) with true.
    2:{ symmetry. apply xaddr1, Hx. lia. }
    change (Zmod.add (W k) 1) with (Zmod.add (W k) (W 1)). change (Zmod.add (W k) 2) with (Zmod.add (W k) (W 2)).
    change (Zmod.add (W k) 3) with (Zmod.add (W k) (W 3)). rewrite !A by lia. reflexivity.
  - exists z. split; [exact (load_extends _ _ _ _ _ He Hl)|exact Hd].
Qed.

Local Arguments coqutil.Map.Memory.load_Z : simpl never.
Local Arguments coqutil.Map.Memory.store_bytes : simpl never.

Definition mk regs pc npc (mem : mem32) xa log tr : RM :=
  {| getRegs := regs; getPc := pc; getNextPc := npc; getMem := mem; getXAddrs := xa; getLog := log; getTrace := tr |}.

Ltac run1_prep Hx Hl Hd :=
  unfold stepf, Run.run1, mk; cbn; rewrite Hl; cbn; rewrite Hx; cbn;
  match goal with |- context [decode RV32IM ?x] => let HH := fresh "HH" in
    assert (HH : decode RV32IM x = _) by exact Hd; rewrite HH end;
  cbn.
Ltac tr_ok := eexists; split; [reflexivity|]; match goal with |- ?t <> None -> _ => destruct t; cbn; congruence end.

Lemma step_addi0 regs pc npc mem xa log tr rd imm :
  FetchAt mem xa pc (IInstruction (Addi rd 0 imm)) -> 0 < rd < 32 ->
  exists tr', stepf (mk regs pc npc mem xa log tr) =
    Some (mk (map.put regs rd (Zmod.add (W 0) (W imm))) npc (Zmod.add npc (W 4)) mem xa log tr') /\ (tr <> None -> tr' <> None).
Proof.
  intros (Hx & z & Hl & Hd) Hrd. assert (Hrd0 : rd <> 0) by lia.
  assert (Eb : ((0 <? rd) && (rd <? 32))%bool = true) by (apply andb_true_iff; split; apply Z.ltb_lt; lia).
  run1_prep Hx Hl Hd. destruct (Z.eq_dec rd 0); [contradiction|]. rewrite Eb. cbn. tr_ok.
Qed.

Lemma step_lw0 regs pc npc mem xa log tr rd imm w :
  FetchAt mem xa pc (IInstruction (Lw rd 0 imm)) -> 0 < rd < 32 -> load4 mem (Zmod.add (W 0) (W imm)) = Some w ->
  exists tr', stepf (mk regs pc npc mem xa log tr) =
    Some (mk (map.put regs rd (W (Zmod.signed (W w)))) npc (Zmod.add npc (W 4)) mem xa log tr') /\ (tr <> None -> tr' <> None).
Proof.
  intros (Hx & z & Hl & Hd) Hrd Hw. assert (Hrd0 : rd <> 0) by lia.
  assert (Eb : ((0 <? rd) && (rd <? 32))%bool = true) by (apply andb_true_iff; split; apply Z.ltb_lt; lia).
  run1_prep Hx Hl Hd.
  match goal with |- context [coqutil.Map.Memory.load_Z ?m ?a 4] =>
    replace (coqutil.Map.Memory.load_Z m a 4) with (Some w) by (symmetry; exact Hw) end.
  cbn. destruct (Z.eq_dec rd 0); [contradiction|]. rewrite Eb. cbn. tr_ok.
Qed.

Lemma step_sw0 regs pc npc mem mem' xa log tr rs2 imm (y : word) :
  FetchAt mem xa pc (IInstruction (Sw 0 rs2 imm)) -> 0 < rs2 < 32 -> map.get regs rs2 = Some y ->
  store4 mem (Zmod.add (W 0) (W imm)) y = Some mem' ->
  exists tr', stepf (mk regs pc npc mem xa log tr) =
    Some (mk regs npc (Zmod.add npc (W 4)) mem' (riscv.Spec.Primitives.invalidateWrittenXAddrs 4 (Zmod.add (W 0) (W imm)) xa) log tr')
    /\ (tr <> None -> tr' <> None).
Proof.
  intros (Hx & z & Hl & Hd) H2 Hg Hs. assert (H20 : rs2 <> 0) by lia.
  assert (Eb : ((0 <? rs2) && (rs2 <? 32))%bool = true) by (apply andb_true_iff; split; apply Z.ltb_lt; lia).
  run1_prep Hx Hl Hd. destruct (Z.eq_dec rs2 0); [contradiction|]. rewrite Eb. cbn.
  match goal with |- context [SortedList.lookup ?l rs2] => replace (SortedList.lookup l rs2) with (Some y) by (symmetry; exact Hg) end.
  cbn.
  rewrite Zmod.of_Z_unsigned. unfold riscv.Platform.Memory.store_bytes, coqutil.Map.Memory.store_Z.
  match goal with |- context [coqutil.Map.Memory.store_bytes ?m ?a ?b] =>
    replace (coqutil.Map.Memory.store_bytes m a b) with (Some mem') by (symmetry; exact Hs) end.
  cbn. tr_ok.
Qed.

Lemma step_bne0 regs pc npc mem xa log tr r1 imm (y : word) :
  FetchAt mem xa pc (IInstruction (Bne r1 0 imm)) -> 0 < r1 < 32 -> map.get regs r1 = Some y ->
  Zmod.eqb (Zmod.umod (Zmod.add pc (W imm)) (W 4)) (W 0) = true ->
  exists tr', stepf (mk regs pc npc mem xa log tr) =
    Some (if Zmod.eqb y (W 0) then mk regs npc (Zmod.add npc (W 4)) mem xa log tr'
          else mk regs (Zmod.add pc (W imm)) (Zmod.add (Zmod.add pc (W imm)) (W 4)) mem xa log tr') /\ (tr <> None -> tr' <> None).
Proof.
  intros (Hx & z & Hl & Hd) H1 Hg Hal. assert (H10 : r1 <> 0) by lia.
  assert (Eb : ((0 <? r1) && (r1 <? 32))%bool = true) by (apply andb_true_iff; split; apply Z.ltb_lt; lia).
  run1_prep Hx Hl Hd. destruct (Z.eq_dec r1 0); [contradiction|]. rewrite Eb. cbn.
  repeat (match goal with |- context [SortedList.lookup ?l r1] => replace (SortedList.lookup l r1) with (Some y) by (symmetry; exact Hg) end; cbn).
  change (@Zmod.eqb 4294967296 y (Zmod.of_Z 4294967296 0)) with (Zmod.eqb y (W 0)).
  destruct (Zmod.eqb y (W 0)); cbn.
  - tr_ok.
  - match goal with |- context [Zmod.eqb ?a ?b] => replace (Zmod.eqb a b) with true by (symmetry; exact Hal) end. cbn. tr_ok.
Qed.

Lemma step_jal regs pc npc mem xa log tr rd imm :
  FetchAt mem xa pc (IInstruction (Jal rd imm)) -> 0 <= rd < 32 ->
  Zmod.eqb (Zmod.umod (Zmod.add pc (W imm)) (W 4)) (W 0) = true ->
  exists tr', stepf (mk regs pc npc mem xa log tr) =
    Some (mk (if Z.eq_dec rd 0 then regs else map.put regs rd (Zmod.add pc (W 4))) (Zmod.add pc (W imm))
             (Zmod.add (Zmod.add pc (W imm)) (W 4)) mem xa log tr') /\ (tr <> None -> tr' <> None).
Proof.
  intros (Hx & z & Hl & Hd) Hrd Hal. run1_prep Hx Hl Hd.
  match goal with |- context [Zmod.eqb ?a ?b] => replace (Zmod.eqb a b) with true by (symmetry; exact Hal) end. cbn.
  destruct (Z.eq_dec rd 0) as [|Hr]; cbn; [tr_ok|].
  assert (Eb : ((0 <? rd) && (rd <? 32))%bool = true) by (apply andb_true_iff; split; apply Z.ltb_lt; lia).
  rewrite Eb. cbn. tr_ok.
Qed.

(** * Exécutions silencieuses : [strobe] vaut 0 avant chaque pas *)
Definition strobeZ (m : RM) : option Z := load4 (getMem m) (W 1280).

Definition Quiet (n : nat) (m m' : RM) : Prop :=
  steps n m = Some m' /\ forall i mi, (i < n)%nat -> steps i m = Some mi -> strobeZ mi = Some 0.

Lemma Quiet0 m : Quiet 0 m m.
Proof. split; [reflexivity|lia]. Qed.

Lemma Quiet1 m m1 : stepf m = Some m1 -> strobeZ m = Some 0 -> Quiet 1 m m1.
Proof.
  intros E Hs. split; [cbn; rewrite E; reflexivity|]. intros i mi Hi H.
  destruct i; [|lia]. cbn in H. inversion H; subst. exact Hs.
Qed.

Lemma steps_app a : forall b m m1, steps a m = Some m1 -> steps (a + b) m = steps b m1.
Proof.
  induction a as [|a IH]; intros b m m1 H; cbn in H |- *; [inversion H; reflexivity|].
  destruct (stepf m) as [m0|]; [|discriminate]. exact (IH _ _ _ H).
Qed.

Lemma Quiet_app a b m m1 m2 : Quiet a m m1 -> Quiet b m1 m2 -> Quiet (a + b) m m2.
Proof.
  intros [E1 Q1] [E2 Q2]. split; [rewrite (steps_app _ _ _ _ E1); exact E2|].
  intros i mi Hi H. destruct (Nat.lt_ge_cases i a) as [C|C]; [exact (Q1 i mi C H)|].
  replace i with (a + (i - a))%nat in H by lia. rewrite (steps_app _ _ _ _ E1) in H.
  apply (Q2 (i - a)%nat); [lia|exact H].
Qed.

Lemma Quiet_cons n m m1 m' : stepf m = Some m1 -> strobeZ m = Some 0 -> Quiet n m1 m' -> Quiet (S n) m m'.
Proof. intros E Hs Q. exact (Quiet_app 1 n _ _ _ (Quiet1 _ _ E Hs) Q). Qed.

(** ** Cadre : le mot [strobe] pendant [ctl_step] *)
Lemma steps_frame e n : forall m m', steps n m = Some m' -> steps n (addm e m) = Some (addm e m').
Proof.
  induction n as [|n IH]; intros m m' H; cbn in H |- *; [inversion H; reflexivity|].
  destruct (stepf m) as [m1|] eqn:E; [|discriminate]. rewrite (stepf_frame e _ _ E). exact (IH _ _ H).
Qed.

Lemma steps_keeps n : forall m m', steps n m = Some m' -> keeps m m'.
Proof.
  induction n as [|n IH]; intros m m' H; cbn in H; [inversion H; intros k; auto|].
  destruct (stepf m) as [m1|] eqn:E; [|discriminate]. intros k Hk. exact (IH _ _ H k (stepf_dom _ _ E k Hk)).
Qed.

Lemma steps_prefix n : forall i m m', steps n m = Some m' -> (i <= n)%nat -> exists mi, steps i m = Some mi.
Proof.
  induction n as [|n IH]; intros i m m' H Hi; destruct i as [|i]; cbn in H |- *; eauto; [lia|].
  destruct (stepf m) as [m1|]; [|discriminate]. apply (IH i m1 m' H). lia.
Qed.

Lemma disjoint_keeps (e : mem32) (m m' : RM) : map.disjoint e (getMem m) -> keeps m m' -> map.disjoint e (getMem m').
Proof.
  intros Hd Hk k v1 v2 G1 G2. destruct (map.get (getMem m) k) as [b|] eqn:G; [exact (Hd k v1 b G1 G)|].
  rewrite (Hk k G) in G2. discriminate.
Qed.

Lemma Quiet_frame (e : mem32) n m m' z : map.disjoint e (getMem m) -> load4 e (W 1280) = Some z -> z = 0 ->
  steps n m = Some m' -> Quiet n (addm e m) (addm e m').
Proof.
  intros Hd Hl -> H. split; [exact (steps_frame e _ _ _ H)|]. intros i mi Hi Hmi.
  destruct (steps_prefix n i _ _ H ltac:(lia)) as [si Hsi]. rewrite (steps_frame e _ _ _ Hsi) in Hmi.
  inversion Hmi; subst. unfold strobeZ, addm; cbn [getMem].
  rewrite map.putmany_comm by exact (disjoint_keeps _ _ _ Hd (steps_keeps _ _ _ Hsi)).
  apply load_Z_frame. exact Hl.
Qed.

(** * Les états du programme *)
Section Loop.
  Variables L U D : word.
  Hypothesis HD : 0 <= Zmod.signed D < Zmod.signed U.
  Hypothesis HU : Zmod.signed U <= 8191.
  Hypothesis HL : 0 <= Zmod.signed L <= 32767.
  Hypothesis Hroom : 2 * margin (Zmod.signed U) (Zmod.signed D) <= Zmod.signed L.

  Local Notation sL := (Zmod.signed L).
  Local Notation sU := (Zmod.signed U).
  Local Notation sD := (Zmod.signed D).
  Local Notation cmd s un := (Controller.filter sL sU sD s (Zmod.signed un)).

  Record Base (s x v un u : word) (m : RM) : Prop := {
    b_mem : MemInv s x v un u L U D (getMem m);
    b_x : XCode (getXAddrs m);
    b_regs : forall r, 0 < r < 32 -> exists w, map.get (getRegs m) r = Some w;
    b_sp : map.get (getRegs m) 2 = Some (W 1264);
    b_npc : getNextPc m = Zmod.add (getPc m) (W 4);
    b_tr : getTrace m <> None }.

  (** Tête de boucle. *)
  Definition Head (x v un u : word) (m : RM) : Prop := Base (W 0) x v un u m /\ getPc m = W 4.
  (** Boucle d'attente, commande publiée. *)
  Definition AtWait (m : RM) : Prop := getPc m = W 32 \/ (getPc m = W 36 /\ map.get (getRegs m) 5 = Some (W 1)).
  Definition Wait (x v un r : word) (m : RM) : Prop :=
    Base (W 1) x v un r m /\ AtWait m /\ Zmod.signed r = cmd (Zmod.signed x, Zmod.signed v) un.

  Lemma regs_put (regs : regs32) k y : (forall r, 0 < r < 32 -> exists w, map.get regs r = Some w) ->
    forall r, 0 < r < 32 -> exists w, map.get (map.put regs k y) r = Some w.
  Proof. intros H r Hr. rewrite map.get_put_dec. destruct (Z.eqb k r); eauto. Qed.

  Lemma strobe_of s x v un u m : Base s x v un u m -> strobeZ m = Some (Zmod.unsigned s).
  Proof. intros H. exact (inv_strobe _ _ _ _ _ _ _ _ _ (b_mem _ _ _ _ _ _ H)). Qed.

  Ltac code Hm Hx k :=
    exact (fetch _ _ k _ (inv_code _ _ _ _ _ _ _ _ _ Hm) Hx ltac:(lia) ltac:(vm_compute; reflexivity)).
  Ltac getr := repeat first [rewrite map.get_put_same | rewrite map.get_put_diff by (vm_compute; discriminate)]; try reflexivity.

  (** De la tête de boucle à la publication. *)
  Lemma head_to_wait x v un u m : Head x v un u m -> safe sL sU sD (Zmod.signed x, Zmod.signed v) ->
    exists n m' r, Quiet n m m' /\ Wait x v un r m'.
  Proof.
    intros [ [Hm Hx Hr Hsp Hn Ht] Hpc] Hsafe.
    destruct m as [regs pc npc mem xa log tr]; cbn [getRegs getPc getNextPc getMem getXAddrs getLog getTrace] in *.
    subst pc npc. change (Zmod.add (W 4) (W 4)) with (W 8). change ({| getRegs := regs |}) with (mk regs (W 4) (W 8) mem xa log tr).
    assert (Hs0 : forall rg p q t, strobeZ (mk rg p q mem xa log t) = Some 0)
      by (intros; exact (inv_strobe _ _ _ _ _ _ _ _ _ Hm)).
    assert (F4 : FetchAt mem xa (W 4) (IInstruction (Addi 10 0 1264))) by code Hm Hx 4.
    assert (F8 : FetchAt mem xa (W 8) (IInstruction (Lw 11 0 1284))) by code Hm Hx 8.
    assert (F12 : FetchAt mem xa (W 12) (IInstruction (Lw 12 0 1288))) by code Hm Hx 12.
    assert (F16 : FetchAt mem xa (W 16) (IInstruction (Lw 13 0 1292))) by code Hm Hx 16.
    assert (F20 : FetchAt mem xa (W 20) (IInstruction (Jal 1 24))) by code Hm Hx 20.
    destruct (step_addi0 regs (W 4) (W 8) mem xa log tr 10 1264 F4 ltac:(lia)) as (t1 & E1 & T1).
    change (Zmod.add (W 0) (W 1264)) with (W 1264) in E1. change (Zmod.add (W 8) (W 4)) with (W 12) in E1.
    set (r1 := map.put regs 10 (W 1264)) in *.
    destruct (step_lw0 r1 (W 8) (W 12) mem xa log t1 11 1284 (Zmod.unsigned L) F8 ltac:(lia)
                (inv_L _ _ _ _ _ _ _ _ _ Hm)) as (t2 & E2 & T2).
    rewrite Zmod.of_Z_unsigned, Zmod.of_Z_signed in E2. change (Zmod.add (W 12) (W 4)) with (W 16) in E2.
    set (r2 := map.put r1 11 L) in *.
    destruct (step_lw0 r2 (W 12) (W 16) mem xa log t2 12 1288 (Zmod.unsigned U) F12 ltac:(lia)
                (inv_U _ _ _ _ _ _ _ _ _ Hm)) as (t3 & E3 & T3).
    rewrite Zmod.of_Z_unsigned, Zmod.of_Z_signed in E3. change (Zmod.add (W 16) (W 4)) with (W 20) in E3.
    set (r3 := map.put r2 12 U) in *.
    destruct (step_lw0 r3 (W 16) (W 20) mem xa log t3 13 1292 (Zmod.unsigned D) F16 ltac:(lia)
                (inv_D _ _ _ _ _ _ _ _ _ Hm)) as (t4 & E4 & T4).
    rewrite Zmod.of_Z_unsigned, Zmod.of_Z_signed in E4. change (Zmod.add (W 20) (W 4)) with (W 24) in E4.
    set (r4 := map.put r3 13 D) in *.
    destruct (step_jal r4 (W 20) (W 24) mem xa log t4 1 24 F20 ltac:(lia) eq_refl) as (t5 & E5 & T5).
    destruct (Z.eq_dec 1 0) as [C|_]; [discriminate C|].
    change (Zmod.add (W 20) (W 4)) with (W 24) in E5.
    change (Zmod.add (W 20) (W 24)) with (W 44) in E5. change (Zmod.add (W 44) (W 4)) with (W 48) in E5.
    set (r5 := map.put r4 1 (W 24)) in *.
    assert (Ht5 : t5 <> None) by (apply T5, T4, T3, T2, T1, Ht).
    (* l'appel : [ctl_step] sur la mémoire privée de [strobe] *)
    pose proof Hm as Hm'. destruct Hm' as (me & msm & [Emem Hdis] & Hstr & Himg).
    set (Msm := mk r5 (W 44) (W 48) msm xa log t5).
    assert (Hregs5 : forall r, 0 < r < 32 -> exists w, map.get r5 r = Some w) by (repeat apply regs_put; exact Hr).
    assert (Hcall : (ptsto_bytes (W 44) binary_ctl * mem_available (W 1008) (W 1264) * words (W 1264) [x; v; un; u] *
                     words (W 1284) [L; U; D] * ptsto_bytes (W 0) boot_bytes)%sep (getMem Msm))
      by (unfold Img in Himg; cbn [getMem Msm mk]; ecancel_assumption).
    destruct (ctl_step_binary_ext Msm (W 44) (W 1008) (W 1264) (W 24) (W 1264) L U D x v un u (W 0) boot_bytes
                (words (W 1284) [L; U; D]) Hcall) as (n & final & r & Hsteps & Hpcf & Hcmd & Hmf & Hod & Hlog & Hb & Hsf &
                  Hnpf & Hxc & Hxb & Hrf & Htf).
    { vm_compute. discriminate. }
    { intros i Hi. rewrite (proj1 binary_ctl_facts) in Hi. rewrite <- Zmod.of_Z_add. cbn [getXAddrs Msm mk]. apply Hx. lia. }
    { intros i Hi. change (Z.of_nat (length boot_bytes)) with 44 in Hi. rewrite <- Zmod.of_Z_add. cbn [getXAddrs Msm mk].
      apply Hx. lia. }
    { reflexivity. }
    { vm_compute. discriminate. }
    { reflexivity. }
    { cbn [getPc Msm mk]. rewrite (proj1 (proj2 binary_ctl_facts)). reflexivity. }
    { reflexivity. }
    { cbn [getRegs Msm mk]. unfold r5. apply map.get_put_same. }
    { reflexivity. }
    { cbn [getRegs Msm mk]. unfold r5, r4, r3, r2, r1. getr. exact Hsp. }
    { cbn [getRegs Msm mk]. unfold r5, r4, r3, r2, r1. getr. }
    { cbn [getRegs Msm mk]. unfold r5, r4, r3, r2, r1. getr. }
    { cbn [getRegs Msm mk]. unfold r5, r4, r3, r2, r1. getr. }
    { cbn [getRegs Msm mk]. unfold r5, r4, r3, r2, r1. getr. }
    { exact Hregs5. }
    { exact Ht5. }
    { exact HD. }
    { exact HU. }
    { exact HL. }
    { exact Hroom. }
    { exact Hsafe. }
    assert (Hload0 : load4 me (W 1280) = Some (Zmod.unsigned (W 0))).
    { apply (sep_load _ _ (emp True)). apply sep_emp_True_r. exact Hstr. }
    pose proof (Quiet_frame me n Msm final _ Hdis Hload0 eq_refl Hsteps) as Qcall.
    assert (EM : addm me Msm = mk r5 (W 44) (W 48) mem xa log t5).
    { unfold addm, Msm, mk; cbn [getRegs getPc getNextPc getMem getXAddrs getLog getTrace]. rewrite <- Emem. reflexivity. }
    rewrite EM in Qcall.
    destruct final as [rf pcf npcf memf xaf logf trf]; cbn [getRegs getPc getNextPc getMem getXAddrs getLog getTrace] in *.
    subst pcf npcf. change (Zmod.add (W 24) (W 4)) with (W 28) in Qcall.
    set (mem1 := map.putmany me memf).
    change (addm me {| getRegs := rf |}) with (mk rf (W 24) (W 28) mem1 xaf logf trf) in Qcall.
    assert (Hm1 : MemInv (W 0) x v un r L U D mem1).
    { exists me, memf. split; [split; [reflexivity|]|split; [exact Hstr|] ].
      - exact (disjoint_keeps me Msm _ Hdis (steps_keeps _ _ _ Hsteps)).
      - unfold Img. ecancel_assumption. }
    assert (Hx1 : XCode xaf).
    { intros i Hi. destruct (Z_lt_ge_dec i 44) as [C|C].
      - specialize (Hxb i ltac:(change (Z.of_nat (length boot_bytes)) with 44; lia)). rewrite <- Zmod.of_Z_add in Hxb. exact Hxb.
      - specialize (Hxc (i - 44) ltac:(rewrite (proj1 binary_ctl_facts); lia)). rewrite <- Zmod.of_Z_add in Hxc.
        replace (44 + (i - 44)) with i in Hxc by lia. exact Hxc. }
    assert (Hsp1 : map.get rf 2 = Some (W 1264)).
    { destruct (Hod 2) as [C|C]; [vm_compute in C; contradiction|]. rewrite <- C. unfold Msm, mk; cbn [getRegs]. unfold r5, r4, r3, r2, r1. getr. exact Hsp. }
    assert (F24 : FetchAt mem1 xaf (W 24) (IInstruction (Addi 5 0 1))) by code Hm1 Hx1 24.
    assert (F28 : FetchAt mem1 xaf (W 28) (IInstruction (Sw 0 5 1280))) by code Hm1 Hx1 28.
    destruct (step_addi0 rf (W 24) (W 28) mem1 xaf logf trf 5 1 F24 ltac:(lia)) as (t6 & E6 & T6).
    change (Zmod.add (W 0) (W 1)) with (W 1) in E6. change (Zmod.add (W 28) (W 4)) with (W 32) in E6.
    set (r6 := map.put rf 5 (W 1)) in *.
    destruct (inv_publish _ _ _ _ _ _ _ _ _ (W 1) Hm1) as (mem2 & Es & Hm2).
    destruct (step_sw0 r6 (W 28) (W 32) mem1 mem2 xaf logf t6 5 1280 (W 1) F28 ltac:(lia)
                ltac:(unfold r6; apply map.get_put_same) Es) as (t7 & E7 & T7).
    change (Zmod.add (W 0) (W 1280)) with (W 1280) in E7. change (Zmod.add (W 32) (W 4)) with (W 36) in E7.
    set (xa2 := riscv.Spec.Primitives.invalidateWrittenXAddrs 4 (W 1280) xaf) in *.
    assert (Hx2 : XCode xa2).
    { intros i Hi. unfold xa2. cbn [riscv.Spec.Primitives.invalidateWrittenXAddrs]. unfold removeXAddr.
      assert (N : forall a : word, 1280 <= Zmod.unsigned a -> negb (Zmod.eqb a (W i)) = true).
      { intros a Ha. apply negb_true_iff. destruct (Zmod.eqb a (W i)) eqn:E; [|reflexivity].
        apply Zmod.eqb_eq in E. subst a. rewrite Zmod.unsigned_of_Z_small in Ha by (change (2 ^ 32) with 4294967296; lia). lia. }
      repeat (apply filter_In; split; [|apply N; vm_compute; discriminate]). apply Hx1, Hi. }
    exists (S (S (S (S (S (n + 2)))))), (mk r6 (W 32) (W 36) mem2 xa2 logf t7), r. split.
    { eapply Quiet_cons; [exact E1|apply Hs0|].
      eapply Quiet_cons; [exact E2|apply Hs0|].
      eapply Quiet_cons; [exact E3|apply Hs0|].
      eapply Quiet_cons; [exact E4|apply Hs0|].
      eapply Quiet_cons; [exact E5|apply Hs0|].
      eapply Quiet_app; [exact Qcall|].
      eapply Quiet_cons; [exact E6|exact (inv_strobe _ _ _ _ _ _ _ _ _ Hm1)|].
      apply Quiet1; [exact E7|exact (inv_strobe _ _ _ _ _ _ _ _ _ Hm1)]. }
    split; [constructor|split; [left; reflexivity|exact Hcmd] ].
    - exact Hm2.
    - exact Hx2.
    - apply regs_put. exact Hrf.
    - cbn [getRegs mk]. unfold r6. getr. exact Hsp1.
    - reflexivity.
    - cbn [getTrace mk]. auto.
  Qed.

  (** La boucle d'attente tourne. *)
  Lemma wait_step x v un r m : Wait x v un r m -> exists m1, stepf m = Some m1 /\ Wait x v un r m1.
  Proof.
    intros ([Hm Hx Hr Hsp Hn Ht] & Hw & Hcmd).
    destruct m as [regs pc npc mem xa log tr]; unfold AtWait in Hw;
      cbn [getRegs getPc getNextPc getMem getXAddrs getLog getTrace] in *.
    destruct Hw as [-> | [-> H5] ]; subst npc.
    - change ({| getRegs := regs |}) with (mk regs (W 32) (W 36) mem xa log tr).
      assert (F : FetchAt mem xa (W 32) (IInstruction (Lw 5 0 1280))) by code Hm Hx 32.
      destruct (step_lw0 regs (W 32) (W 36) mem xa log tr 5 1280 (Zmod.unsigned (W 1)) F ltac:(lia)
                  (inv_strobe _ _ _ _ _ _ _ _ _ Hm)) as (t1 & E & T).
      rewrite Zmod.of_Z_unsigned, Zmod.of_Z_signed in E. change (Zmod.add (W 36) (W 4)) with (W 40) in E.
      eexists. split; [exact E|]. split; [constructor|split; [right; split; [reflexivity|]|exact Hcmd] ].
      + exact Hm.
      + exact Hx.
      + apply regs_put. exact Hr.
      + cbn [getRegs mk]. getr. exact Hsp.
      + reflexivity.
      + cbn [getTrace mk]. auto.
      + cbn [getRegs mk]. getr.
    - change ({| getRegs := regs |}) with (mk regs (W 36) (Zmod.add (W 36) (W 4)) mem xa log tr).
      assert (F : FetchAt mem xa (W 36) (IInstruction (Bne 5 0 (-4)))) by code Hm Hx 36.
      destruct (step_bne0 regs (W 36) (Zmod.add (W 36) (W 4)) mem xa log tr 5 (-4) (W 1) F ltac:(lia) H5 eq_refl)
        as (t1 & E & T).
      change (Zmod.eqb (W 1) (W 0)) with false in E. cbv iota in E.
      change (Zmod.add (W 36) (W (-4))) with (W 32) in E.
      eexists. split; [exact E|]. split; [constructor|split; [left; reflexivity|exact Hcmd] ].
      + exact Hm.
      + exact Hx.
      + exact Hr.
      + exact Hsp.
      + reflexivity.
      + cbn [getTrace mk]. auto.
  Qed.

  (** Après le pas d'environnement : sortie de l'attente, retour en tête de boucle. *)
  Lemma release x v un u m : Base (W 0) x v un u m -> AtWait m -> exists n m', Quiet n m m' /\ Head x v un u m'.
  Proof.
    intros B Hw.
    assert (From32 : forall m0, Base (W 0) x v un u m0 -> getPc m0 = W 32 -> exists n m', Quiet n m0 m' /\ Head x v un u m').
    { intros m0 [Hm Hx Hr Hsp Hn Ht] Hpc.
      destruct m0 as [regs pc npc mem xa log tr]; cbn [getRegs getPc getNextPc getMem getXAddrs getLog getTrace] in *.
      subst pc npc. change ({| getRegs := regs |}) with (mk regs (W 32) (W 36) mem xa log tr).
      assert (Hs0 : forall rg p q t, strobeZ (mk rg p q mem xa log t) = Some 0)
        by (intros; exact (inv_strobe _ _ _ _ _ _ _ _ _ Hm)).
      assert (F32 : FetchAt mem xa (W 32) (IInstruction (Lw 5 0 1280))) by code Hm Hx 32.
      assert (F36 : FetchAt mem xa (W 36) (IInstruction (Bne 5 0 (-4)))) by code Hm Hx 36.
      assert (F40 : FetchAt mem xa (W 40) (IInstruction (Jal 0 (-36)))) by code Hm Hx 40.
      destruct (step_lw0 regs (W 32) (W 36) mem xa log tr 5 1280 (Zmod.unsigned (W 0)) F32 ltac:(lia)
                  (inv_strobe _ _ _ _ _ _ _ _ _ Hm)) as (t1 & E1 & T1).
      rewrite Zmod.of_Z_unsigned, Zmod.of_Z_signed in E1. change (Zmod.add (W 36) (W 4)) with (W 40) in E1.
      set (r1 := map.put regs 5 (W 0)) in *.
      destruct (step_bne0 r1 (W 36) (W 40) mem xa log t1 5 (-4) (W 0) F36 ltac:(lia)
                  ltac:(unfold r1; apply map.get_put_same) eq_refl) as (t2 & E2 & T2).
      change (Zmod.eqb (W 0) (W 0)) with true in E2. cbv iota in E2. change (Zmod.add (W 40) (W 4)) with (W 44) in E2.
      destruct (step_jal r1 (W 40) (W 44) mem xa log t2 0 (-36) F40 ltac:(lia) eq_refl) as (t3 & E3 & T3).
      destruct (Z.eq_dec 0 0) as [_|C]; [|contradiction].
      change (Zmod.add (W 40) (W (-36))) with (W 4) in E3. change (Zmod.add (W 4) (W 4)) with (W 8) in E3.
      exists 3%nat, (mk r1 (W 4) (W 8) mem xa log t3). split.
      { eapply Quiet_cons; [exact E1|apply Hs0|]. eapply Quiet_cons; [exact E2|apply Hs0|].
        apply Quiet1; [exact E3|apply Hs0]. }
      split; [constructor|reflexivity].
      - exact Hm.
      - exact Hx.
      - apply regs_put. exact Hr.
      - cbn [getRegs mk]. unfold r1. getr. exact Hsp.
      - reflexivity.
      - cbn [getTrace mk]. auto. }
    destruct Hw as [Hpc | [Hpc H5] ]; [exact (From32 m B Hpc)|].
    destruct B as [Hm Hx Hr Hsp Hn Ht].
    destruct m as [regs pc npc mem xa log tr]; cbn [getRegs getPc getNextPc getMem getXAddrs getLog getTrace] in *.
    subst pc npc. change ({| getRegs := regs |}) with (mk regs (W 36) (Zmod.add (W 36) (W 4)) mem xa log tr).
    assert (F : FetchAt mem xa (W 36) (IInstruction (Bne 5 0 (-4)))) by code Hm Hx 36.
    destruct (step_bne0 regs (W 36) (Zmod.add (W 36) (W 4)) mem xa log tr 5 (-4) (W 1) F ltac:(lia) H5 eq_refl)
      as (t1 & E & T).
    change (Zmod.eqb (W 1) (W 0)) with false in E. cbv iota in E. change (Zmod.add (W 36) (W (-4))) with (W 32) in E.
    destruct (From32 (mk regs (W 32) (Zmod.add (W 32) (W 4)) mem xa log t1)) as (n & m' & Q & Hh).
    { constructor; cbn [getRegs getPc getNextPc getMem getXAddrs getLog getTrace mk]; auto. }
    { reflexivity. }
    exists (S n), m'. split; [|exact Hh].
    eapply Quiet_cons; [exact E|exact (inv_strobe _ _ _ _ _ _ _ _ _ Hm)|exact Q].
  Qed.

  (** * Le système bouclé *)
  Inductive cstep : RM * (Z * Z) -> RM * (Z * Z) -> Prop :=
  | cstep_cpu m m' s : stepf m = Some m' -> cstep (m, s) (m', s)
  | cstep_env m s z (d : Z) (un' : word) mem' :
      strobeZ m = Some 1 -> load4 (getMem m) (W act_a) = Some z -> - sD <= d <= sD ->
      env_write (getMem m) (W (fst (plant s (Zmod.signed (W z)) d))) (W (snd (plant s (Zmod.signed (W z)) d))) un' = Some mem' ->
      cstep (m, s) (withMem mem' m, plant s (Zmod.signed (W z)) d).

  Inductive reach (c0 : RM * (Z * Z)) : RM * (Z * Z) -> Prop :=
  | reach_refl : reach c0 c0
  | reach_step c c' : reach c0 c -> cstep c c' -> reach c0 c'.

  (** Invariant, avec la commande nominale [un] que porte le capteur. *)
  Definition InvAt (un : word) (c : RM * (Z * Z)) : Prop :=
    exists x v, snd c = (Zmod.signed x, Zmod.signed v) /\ safe sL sU sD (snd c) /\
      exists n m' r, Quiet n (fst c) m' /\ Wait x v un r m'.

  Lemma track (s : Z * Z) : safe sL sU sD s -> in_track sL s.
  Proof. intros H. refine (safe_in_track sL sU sD _ _ H); lia. Qed.

  Lemma sensor_range (s : Z * Z) : safe sL sU sD s ->
    Zmod.signed (W (fst s)) = fst s /\ Zmod.signed (W (snd s)) = snd s.
  Proof.
    destruct s as [a b]. intros H.
    assert (Hv : - (sL + (sU - sD)) <= b <= sL + (sU - sD)) by (refine (safe_vbound sL sU sD a b _ _ H); lia).
    pose proof (track _ H) as Hx. unfold in_track in Hx; cbn [fst snd] in *.
    split; apply sg_of_Z; lia.
  Qed.

  (** Le pas d'environnement depuis un état d'attente. *)
  Lemma env_inv x v un r m d (un' : word) :
    Wait x v un r m -> safe sL sU sD (Zmod.signed x, Zmod.signed v) -> - sD <= d <= sD ->
    let s' := plant (Zmod.signed x, Zmod.signed v) (Zmod.signed r) d in
    exists mem', env_write (getMem m) (W (fst s')) (W (snd s')) un' = Some mem' /\ InvAt un' (withMem mem' m, s').
  Proof.
    intros ([Hm Hx Hr Hsp Hn Ht] & Hw & Hcmd) Hsafe Hd s'.
    assert (Hs' : safe sL sU sD s').
    { unfold s'. rewrite Hcmd. apply filter_safe; try lia; assumption. }
    destruct (sensor_range s' Hs') as [Rx Rv].
    destruct (inv_env _ _ _ _ _ _ _ _ _ (W (fst s')) (W (snd s')) un' Hm) as (mem' & Ew & Hm').
    exists mem'. split; [exact Ew|].
    destruct (release (W (fst s')) (W (snd s')) un' r (withMem mem' m)) as (n & m1 & Q & Hh).
    { destruct m; constructor; assumption. }
    { destruct m; exact Hw. }
    destruct (head_to_wait _ _ _ _ _ Hh) as (n2 & m2 & r2 & Q2 & Hw2); [rewrite Rx, Rv, <- surjective_pairing; exact Hs'|].
    exists (W (fst s')), (W (snd s')). cbn [fst snd]. rewrite Rx, Rv, <- surjective_pairing.
    split; [reflexivity|]. split; [exact Hs'|].
    exists (n + n2)%nat, m2, r2. split; [exact (Quiet_app _ _ _ _ _ Q Q2)|exact Hw2].
  Qed.

  Lemma cstep_inv c c' : (exists un, InvAt un c) -> cstep c c' -> exists un, InvAt un c'.
  Proof.
    intros (un & x & v & Es & Hsafe & n & m1 & r & [Q Hq] & Hw) Hc.
    destruct Hc as [m m' s E | m s z d un' mem' Hstr Hact Hd Hwr]; cbn [fst snd] in *.
    - exists un, x, v. cbn [fst snd]. split; [exact Es|]. split; [exact Hsafe|].
      destruct n as [|n].
      + cbn in Q. inversion Q; subst m1. destruct (wait_step _ _ _ _ _ Hw) as (m2 & E2 & Hw2).
        assert (m2 = m') by congruence. subst m2. exists 0%nat, m', r. split; [apply Quiet0|exact Hw2].
      + cbn in Q. rewrite E in Q. exists n, m1, r. split; [split; [exact Q|]|exact Hw].
        intros i mi Hi Hmi. apply (Hq (S i)); [lia|]. cbn. rewrite E. exact Hmi.
    - destruct n as [|n]; [|pose proof (Hq 0%nat m ltac:(lia) eq_refl); congruence].
      cbn in Q. inversion Q; subst m1. subst s.
      assert (Hz : z = Zmod.unsigned r).
      { destruct Hw as ([Hm _ _ _ _ _] & _). unfold act_a in Hact. rewrite (inv_u _ _ _ _ _ _ _ _ _ Hm) in Hact. congruence. }
      subst z. rewrite Zmod.of_Z_unsigned in *.
      destruct (env_inv _ _ _ _ _ d un' Hw Hsafe Hd) as (mem2 & Ew & HI). cbv zeta in Ew, HI.
      assert (mem2 = mem') by congruence. subst mem2. exists un'. exact HI.
  Qed.

  (** ** Depuis le reset *)
  (** État au reset : [pc] = 0, registres quelconques mais définis, pile et actionneur quelconques ; le capteur porte l'état
      ([x], [v]) et la commande nominale [un] ; [strobe] = 0 ; le code est exécutable. *)
  Definition reset_state (x v un : word) (m : RM) : Prop :=
    getPc m = W 0 /\ getNextPc m = W 4 /\ (forall r, 0 < r < 32 -> exists w, map.get (getRegs m) r = Some w) /\
    XCode (getXAddrs m) /\ getTrace m <> None /\ exists u, MemInv (W 0) x v un u L U D (getMem m).

  Lemma reset_inv x v un m s : reset_state x v un m -> safe sL sU sD (Zmod.signed x, Zmod.signed v) ->
    s = (Zmod.signed x, Zmod.signed v) -> InvAt un (m, s).
  Proof.
    intros (Hpc & Hnpc & Hr & Hx & Ht & u & Hm) Hsafe ->.
    destruct m as [regs pc npc mem xa log tr]; cbn [getRegs getPc getNextPc getMem getXAddrs getLog getTrace] in *.
    subst pc npc. change ({| getRegs := regs |}) with (mk regs (W 0) (W 4) mem xa log tr).
    assert (F : FetchAt mem xa (W 0) (IInstruction (Addi 2 0 1264))) by code Hm Hx 0.
    destruct (step_addi0 regs (W 0) (W 4) mem xa log tr 2 1264 F ltac:(lia)) as (t1 & E & T).
    change (Zmod.add (W 0) (W 1264)) with (W 1264) in E. change (Zmod.add (W 4) (W 4)) with (W 8) in E.
    set (m1 := mk (map.put regs 2 (W 1264)) (W 4) (W 8) mem xa log t1) in *.
    assert (Hh : Head x v un u m1).
    { split; [constructor|reflexivity].
      - exact Hm.
      - exact Hx.
      - apply regs_put. exact Hr.
      - cbn [getRegs m1 mk]. apply map.get_put_same.
      - reflexivity.
      - cbn [getTrace m1 mk]. auto. }
    destruct (head_to_wait _ _ _ _ _ Hh Hsafe) as (n & m2 & r & Q & Hw).
    exists x, v. cbn [fst snd]. split; [reflexivity|]. split; [exact Hsafe|].
    exists (S n), m2, r. split; [|exact Hw].
    eapply Quiet_cons; [exact E|exact (inv_strobe _ _ _ _ _ _ _ _ _ Hm)|exact Q].
  Qed.

  Lemma reach_inv x v un m0 c : reset_state x v un m0 -> safe sL sU sD (Zmod.signed x, Zmod.signed v) ->
    reach (m0, (Zmod.signed x, Zmod.signed v)) c -> exists un1, InvAt un1 c.
  Proof.
    intros H0 Hs Hc. induction Hc as [|c c' _ IH Hstep]; [exists un; exact (reset_inv _ _ _ _ _ H0 Hs eq_refl)|].
    exact (cstep_inv _ _ IH Hstep).
  Qed.

  (** Sûreté : à toute étape atteinte depuis le reset, le chariot est dans l'invariant et sur la piste, le processeur n'échoue
      pas, et quand la commande est publiée elle est celle du filtre pour la mesure du capteur. *)
  Theorem loop_safe x v un m0 m s : reset_state x v un m0 -> safe sL sU sD (Zmod.signed x, Zmod.signed v) ->
    reach (m0, (Zmod.signed x, Zmod.signed v)) (m, s) ->
    safe sL sU sD s /\ in_track sL s /\ stepf m <> None /\
    (strobeZ m = Some 1 -> exists r nom : word,
       load4 (getMem m) (W act_a) = Some (Zmod.unsigned r) /\ load4 (getMem m) (W 1272) = Some (Zmod.unsigned nom) /\
       Zmod.signed r = cmd s nom).
  Proof.
    intros H0 Hs Hc. destruct (reach_inv _ _ _ _ _ H0 Hs Hc) as (un1 & a & b & Es & Hsafe & n & m1 & r & [Q Hq] & Hw).
    cbn [fst snd] in *. split; [exact Hsafe|]. split; [exact (track _ Hsafe)|].
    split.
    - destruct n as [|n].
      + cbn in Q. inversion Q; subst m1. destruct (wait_step _ _ _ _ _ Hw) as (m2 & E & _). congruence.
      + cbn in Q. destruct (stepf m); [discriminate|discriminate Q].
    - intros Hstr. destruct n as [|n]; [|pose proof (Hq 0%nat m ltac:(lia) eq_refl); congruence].
      cbn in Q. inversion Q; subst m1. destruct Hw as ([Hm _ _ _ _ _] & _ & Hcmd). exists r, un1.
      split; [exact (inv_u _ _ _ _ _ _ _ _ _ Hm)|]. split; [exact (inv_un _ _ _ _ _ _ _ _ _ Hm)|].
      rewrite Es. exact Hcmd.
  Qed.

  (** Pas de blocage : de tout état atteint, le programme publie une commande après un nombre fini de pas. *)
  Theorem loop_progress x v un m0 m s : reset_state x v un m0 -> safe sL sU sD (Zmod.signed x, Zmod.signed v) ->
    reach (m0, (Zmod.signed x, Zmod.signed v)) (m, s) -> exists n m', steps n m = Some m' /\ strobeZ m' = Some 1.
  Proof.
    intros H0 Hs Hc. destruct (reach_inv _ _ _ _ _ H0 Hs Hc) as (un1 & a & b & _ & _ & n & m1 & r & [Q _] & Hw).
    exists n, m1. split; [exact Q|]. exact (strobe_of _ _ _ _ _ _ (proj1 Hw)).
  Qed.

  Lemma reach_cpu c0 n : forall m m' s, reach c0 (m, s) -> steps n m = Some m' -> reach c0 (m', s).
  Proof.
    induction n as [|n IH]; intros m m' s Hc H; cbn in H; [inversion H; subst; exact Hc|].
    destruct (stepf m) as [m1|] eqn:E; [|discriminate].
    exact (IH m1 m' s (reach_step _ _ _ Hc (cstep_cpu _ _ _ E)) H).
  Qed.

  (** Trajectoire du modèle : à chaque mesure la commande [filter], puis la perturbation [d] et la nominale suivante. *)
  Fixpoint drive (s : Z * Z) (un : word) (l : list (Z * word)) : Z * Z :=
    match l with
    | [] => s
    | (d, un') :: rest => drive (plant s (cmd s un) d) un' rest
    end.

  (** Le programme applique le modèle : toute suite de perturbations et de nominales produit sa trajectoire. *)
  Theorem loop_follows_model x v un m0 (l : list (Z * word)) :
    reset_state x v un m0 -> safe sL sU sD (Zmod.signed x, Zmod.signed v) -> Forall (fun p => - sD <= fst p <= sD) l ->
    exists m, reach (m0, (Zmod.signed x, Zmod.signed v)) (m, drive (Zmod.signed x, Zmod.signed v) un l).
  Proof.
    intros H0 Hs Hl. set (c0 := (m0, (Zmod.signed x, Zmod.signed v))).
    assert (G : forall l m s nom, Forall (fun p => - sD <= fst p <= sD) l -> reach c0 (m, s) -> InvAt nom (m, s) ->
                 exists m', reach c0 (m', drive s nom l)).
    { clear l Hl. induction l as [|[d un'] rest IH]; intros m s nom Hl Hc HI; [exists m; exact Hc|].
      inversion Hl as [|? ? Hd Hrest]; subst. cbn [fst] in Hd.
      destruct HI as (a & b & Es & Hsafe & n & m1 & r & [Q _] & Hw). cbn [fst snd] in *. subst s.
      pose proof (reach_cpu _ _ _ _ _ Hc Q) as Hc1.
      destruct (env_inv _ _ _ _ _ d un' Hw Hsafe Hd) as (mem' & Ew & HI'). cbv zeta in Ew, HI'.
      pose proof Hw as ([Hm _ _ _ _ _] & _ & Hcmd).
      assert (Hstep : cstep (m1, (Zmod.signed a, Zmod.signed b))
                (withMem mem' m1, plant (Zmod.signed a, Zmod.signed b) (Zmod.signed r) d)).
      { replace (Zmod.signed r) with (Zmod.signed (W (Zmod.unsigned r))) in Ew |- * by (rewrite Zmod.of_Z_unsigned; reflexivity).
        apply cstep_env with (un' := un'); [exact (inv_strobe _ _ _ _ _ _ _ _ _ Hm)|exact (inv_u _ _ _ _ _ _ _ _ _ Hm)
                                           |exact Hd|exact Ew]. }
      cbn [drive]. rewrite <- Hcmd. exact (IH _ _ _ Hrest (reach_step _ _ _ Hc1 Hstep) HI'). }
    exact (G l m0 _ un Hl (reach_refl _) (reset_inv _ _ _ _ _ H0 Hs eq_refl)).
  Qed.
End Loop.

(** Un seul parcours des dépendances pour les trois théorèmes. *)
Definition loop_theorems := (@loop_safe, @loop_progress, @loop_follows_model).
Print Assumptions loop_theorems.
