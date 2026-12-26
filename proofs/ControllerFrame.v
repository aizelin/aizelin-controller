(** Cadre pour [Run.run1 RV32IM] (machine [Minimal]) : un pas qui réussit sur une mémoire [m] réussit à l'identique sur
    [putmany e m] (les octets de [m] l'emportent), sans toucher [e], et n'ajoute aucune adresse à [m].
    Résultat : [stepf_frame], [stepf_dom]. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.SortedListZ.
Require Import coqutil.Map.Memory coqutil.Word.LittleEndianList coqutil.Word.Bitwidth coqutil.Word.Properties.
From Stdlib Require Import Zmod.Bits.
Require Import riscv.Spec.Decode riscv.Utility.Utility riscv.Utility.Monads.
Require Import riscv.Platform.RiscvMachine riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Spec.Machine riscv.Spec.LeakageOfInstr.
Require riscv.Spec.Execute riscv.Spec.ExecuteI riscv.Spec.ExecuteI64 riscv.Spec.ExecuteM riscv.Spec.ExecuteM64 riscv.Spec.ExecuteCSR.
Require riscv.Spec.CSRSpec riscv.Spec.CSRGetSet.
From AizelinController Require Import ControllerMachine.
Local Open Scope Z_scope.
#[local] Existing Instance riscv.Platform.Minimal.IsRiscvMachine.
Local Arguments map.putmany : simpl never.
Local Arguments coqutil.Map.Memory.store_bytes : simpl never.

Definition addm (e : mem32) (m : RM) : RM :=
  {| getRegs := getRegs m; getPc := getPc m; getNextPc := getNextPc m; getMem := map.putmany e (getMem m);
     getXAddrs := getXAddrs m; getLog := getLog m; getTrace := getTrace m |}.

Definition keeps (m m' : RM) : Prop := forall k, map.get (getMem m) k = None -> map.get (getMem m') k = None.

Definition Framed {A} (c : OState RM A) : Prop :=
  forall m a m', c m = (Some a, m') -> keeps m m' /\ forall e, c (addm e m) = (Some a, addm e m').

Lemma Framed_Return {A} (a : A) : Framed (Return a).
Proof. intros m b m' H. cbn in H. inversion H; subst. split; [intros k; auto|intros e; reflexivity]. Qed.

Lemma Framed_Bind {A B} (c : OState RM A) (f : A -> OState RM B) :
  Framed c -> (forall a, Framed (f a)) -> Framed (Bind c f).
Proof.
  intros Hc Hf m b m' H. cbn in H. destruct (c m) as [ [a|] m1 ] eqn:E; [|discriminate].
  destruct (Hc _ _ _ E) as [K1 F1]. destruct (Hf a _ _ _ H) as [K2 F2]. split.
  - intros k Hk. apply K2, K1, Hk.
  - intros e. cbn. rewrite F1. apply F2.
Qed.

(** * Mémoire *)
Lemma load_Z_frame (e m : mem32) a n z : coqutil.Map.Memory.load_Z m a n = Some z -> coqutil.Map.Memory.load_Z (map.putmany e m) a n = Some z.
Proof.
  unfold coqutil.Map.Memory.load_Z. destruct (coqutil.Map.Memory.load_bytes m a n) as [bs|] eqn:E; [|discriminate].
  rewrite (load_bytes_putmany_right _ _ _ _ _ E). auto.
Qed.

Lemma store_bytes_frame (e m m1 : mem32) a bs : coqutil.Map.Memory.store_bytes m a bs = Some m1 ->
  coqutil.Map.Memory.store_bytes (map.putmany e m) a bs = Some (map.putmany e m1) /\
  (forall k, map.get m k = None -> map.get m1 k = None).
Proof.
  unfold coqutil.Map.Memory.store_bytes. destruct (coqutil.Map.Memory.load_bytes m a (length bs)) as [old|] eqn:E; [|discriminate].
  intros H. assert (Em : m1 = coqutil.Map.Memory.unchecked_store_bytes m a bs) by congruence. subst m1. clear H. rewrite (load_bytes_putmany_right _ _ _ _ _ E). split.
  - unfold coqutil.Map.Memory.unchecked_store_bytes. f_equal. symmetry. exact (map.putmany_assoc _ _ _).
  - intros k Hk. unfold coqutil.Map.Memory.unchecked_store_bytes. rewrite map.get_putmany_dec, Hk.
    destruct (map.get (OfListWord.map.of_list_word_at a bs) k) as [b|] eqn:G; [|reflexivity]. exfalso.
    rewrite OfListWord.map.get_of_list_word_at in G; try exact _; try lia.
    assert (Hi : (Z.to_nat (Zmod.unsigned (Zmod.sub k a)) < length bs)%nat)
      by (apply nth_error_Some; rewrite G; discriminate).
    pose proof (nth_error_load_bytes _ _ _ _ E _ Hi) as Hm.
    pose proof (bits.unsigned_range (Zmod.sub k a) ltac:(lia)).
    rewrite Z2Nat.id in Hm by lia. rewrite Zmod.of_Z_unsigned in Hm.
    replace (Zmod.add a (Zmod.sub k a)) with k in Hm by ring. rewrite Hk in Hm.
    assert (Hn : nth_error old (Z.to_nat (Zmod.unsigned (Zmod.sub k a))) = None) by congruence.
    apply nth_error_None in Hn. pose proof (length_load_bytes _ _ _ _ E). lia.
Qed.

(** * Primitives de [Minimal] *)
Ltac gnorm H := cbn in H; cbv [OStateOperations.put OStateOperations.get OStateOperations.fail_hard] in H; cbn in H.
Ltac gnormg := unfold addm; cbn; cbv [OStateOperations.put OStateOperations.get OStateOperations.fail_hard]; cbn.
Ltac fr_rec H :=
  match type of H with
  | context [match ?x with _ => _ end] => let E := fresh "E" in destruct x eqn:E; gnorm H; try gnormg; fr_rec H
  | _ => first [ discriminate H
               | inversion H; subst; first [intros ? ?; assumption
                                           | gnormg; repeat match goal with E : _ = _ |- _ => rewrite E end; reflexivity] ]
  end.
Ltac fr := intros [regs pc npc mem xa lg tr] a0 m' H; split; [|intros e; gnormg]; gnorm H; fr_rec H.

Lemma Framed_getRegister r : Framed (@Spec.Machine.getRegister (OState RM) (bits 32) _ _ _ r).
Proof. fr. Qed.
Lemma Framed_setRegister r v : Framed (@Spec.Machine.setRegister (OState RM) (bits 32) _ _ _ r v).
Proof. fr. Qed.
Lemma Framed_getPC : Framed (@Spec.Machine.getPC (OState RM) (bits 32) _ _ _).
Proof. fr. Qed.
Lemma Framed_setPC v : Framed (@Spec.Machine.setPC (OState RM) (bits 32) _ _ _ v).
Proof. fr. Qed.
Lemma Framed_endCycleNormal : Framed (@Spec.Machine.endCycleNormal (OState RM) (bits 32) _ _ _).
Proof. fr. Qed.
Lemma Framed_endCycleEarly A : Framed (@Spec.Machine.endCycleEarly (OState RM) (bits 32) _ _ _ A).
Proof. fr. Qed.
Lemma Framed_getCSRField f : Framed (@Spec.Machine.getCSRField (OState RM) (bits 32) _ _ _ f).
Proof. fr. Qed.
Lemma Framed_setCSRField f v : Framed (@Spec.Machine.setCSRField (OState RM) (bits 32) _ _ _ f v).
Proof. fr. Qed.
Lemma Framed_getPrivMode : Framed (@Spec.Machine.getPrivMode (OState RM) (bits 32) _ _ _).
Proof. fr. Qed.
Lemma Framed_setPrivMode v : Framed (@Spec.Machine.setPrivMode (OState RM) (bits 32) _ _ _ v).
Proof. fr. Qed.
Lemma Framed_fence a b : Framed (@Spec.Machine.fence (OState RM) (bits 32) _ _ _ a b).
Proof. fr. Qed.
Lemma Framed_translate a b c : Framed (@Spec.Machine.translate (OState RM) (bits 32) _ _ _ _ a b c).
Proof. fr. Qed.
Lemma Framed_flushTLB : Framed (@Spec.Machine.flushTLB (OState RM) (bits 32) _ _ _ _).
Proof. fr. Qed.
Lemma Framed_makeReservation a : Framed (@Spec.Machine.makeReservation (OState RM) (bits 32) _ _ _ a).
Proof. fr. Qed.
Lemma Framed_clearReservation a : Framed (@Spec.Machine.clearReservation (OState RM) (bits 32) _ _ _ a).
Proof. fr. Qed.
Lemma Framed_checkReservation a : Framed (@Spec.Machine.checkReservation (OState RM) (bits 32) _ _ _ a).
Proof. fr. Qed.
Lemma Framed_leakEvent ev : Framed (leakEvent ev : OState RM unit).
Proof. fr. Qed.

(** Les lectures : même forme pour les quatre tailles. *)
Ltac frload :=
  intros [regs pc npc mem xa lg tr] a0 m' H; split; [|intros e; gnormg]; gnorm H; cbv [fail_if_None] in *;
  match type of H with context [coqutil.Map.Memory.load_Z ?m ?a ?n] =>
    let E := fresh "E" in destruct (coqutil.Map.Memory.load_Z m a n) eqn:E; gnorm H; [|discriminate H];
    try (rewrite (fun e => load_Z_frame e _ _ _ _ E); gnormg) end;
  fr_rec H.

Lemma Framed_loadByte k a : Framed (@Spec.Machine.loadByte (OState RM) (bits 32) _ _ _ k a).
Proof. frload. Qed.
Lemma Framed_loadHalf k a : Framed (@Spec.Machine.loadHalf (OState RM) (bits 32) _ _ _ k a).
Proof. frload. Qed.
Lemma Framed_loadWord k a : Framed (@Spec.Machine.loadWord (OState RM) (bits 32) _ _ _ k a).
Proof. frload. Qed.
Lemma Framed_loadDouble k a : Framed (@Spec.Machine.loadDouble (OState RM) (bits 32) _ _ _ k a).
Proof. frload. Qed.

Lemma Framed_storeN n k a v : Framed (@riscv.Platform.Minimal.storeN 32 _ mem32 regs32 n k a v).
Proof.
  intros [regs pc npc mem xa lg tr] a0 m' H. gnorm H. cbv [fail_if_None] in H.
  destruct (riscv.Platform.Memory.store_bytes n mem a v) as [mem1|] eqn:E; gnorm H; [|discriminate H].
  inversion H; subst. unfold riscv.Platform.Memory.store_bytes, coqutil.Map.Memory.store_Z in E.
  split.
  - intros x Hx. exact (proj2 (store_bytes_frame map.empty _ _ _ _ E) x Hx).
  - intros e. unfold addm.
    cbv beta iota delta [riscv.Platform.Minimal.storeN fail_if_None riscv.Platform.Memory.store_bytes coqutil.Map.Memory.store_Z
      Monads.Bind Monads.Return Monads.OState_Monad OStateOperations.get OStateOperations.put OStateOperations.fail_hard
      getMem].
    rewrite (proj1 (store_bytes_frame e _ _ _ _ E)). reflexivity.
Qed.
Lemma Framed_storeByte k a v : Framed (@Spec.Machine.storeByte (OState RM) (bits 32) _ _ _ k a v).
Proof. exact (Framed_storeN 1 k a v). Qed.
Lemma Framed_storeHalf k a v : Framed (@Spec.Machine.storeHalf (OState RM) (bits 32) _ _ _ k a v).
Proof. exact (Framed_storeN 2 k a v). Qed.
Lemma Framed_storeWord k a v : Framed (@Spec.Machine.storeWord (OState RM) (bits 32) _ _ _ k a v).
Proof. exact (Framed_storeN 4 k a v). Qed.
Lemma Framed_storeDouble k a v : Framed (@Spec.Machine.storeDouble (OState RM) (bits 32) _ _ _ k a v).
Proof. exact (Framed_storeN 8 k a v). Qed.

Lemma Framed_getCSR_Time : Framed (@Spec.Machine.getCSR_Time (OState RM) (bits 32) _ _ _ _).
Proof. cbv [Spec.Machine.getCSR_Time Spec.Machine.DefaultRiscvState]; fr. Qed.
Lemma Framed_getCSR_Cycle : Framed (@Spec.Machine.getCSR_Cycle (OState RM) (bits 32) _ _ _ _).
Proof. cbv [Spec.Machine.getCSR_Cycle Spec.Machine.DefaultRiscvState]; fr. Qed.
Lemma Framed_getCSR_InstRet : Framed (@Spec.Machine.getCSR_InstRet (OState RM) (bits 32) _ _ _ _).
Proof. cbv [Spec.Machine.getCSR_InstRet Spec.Machine.DefaultRiscvState]; fr. Qed.

(** * Instructions, puis [run1] *)
Ltac framed :=
  match goal with
  | |- Framed (Bind _ _) => apply Framed_Bind; [ framed | let a := fresh "a" in intros a; framed ]
  | |- Framed (Return _) => apply Framed_Return
  | |- Framed (Spec.Machine.getRegister _) => apply Framed_getRegister
  | |- Framed (Spec.Machine.setRegister _ _) => apply Framed_setRegister
  | |- Framed Spec.Machine.getPC => apply Framed_getPC
  | |- Framed (Spec.Machine.setPC _) => apply Framed_setPC
  | |- Framed (Spec.Machine.loadByte _ _) => apply Framed_loadByte
  | |- Framed (Spec.Machine.loadHalf _ _) => apply Framed_loadHalf
  | |- Framed (Spec.Machine.loadWord _ _) => apply Framed_loadWord
  | |- Framed (Spec.Machine.loadDouble _ _) => apply Framed_loadDouble
  | |- Framed (Spec.Machine.storeByte _ _ _) => apply Framed_storeByte
  | |- Framed (Spec.Machine.storeHalf _ _ _) => apply Framed_storeHalf
  | |- Framed (Spec.Machine.storeWord _ _ _) => apply Framed_storeWord
  | |- Framed (Spec.Machine.storeDouble _ _ _) => apply Framed_storeDouble
  | |- Framed Spec.Machine.endCycleNormal => apply Framed_endCycleNormal
  | |- Framed (Spec.Machine.endCycleEarly _) => apply Framed_endCycleEarly
  | |- Framed (Spec.Machine.getCSRField _) => apply Framed_getCSRField
  | |- Framed (Spec.Machine.setCSRField _ _) => apply Framed_setCSRField
  | |- Framed Spec.Machine.getPrivMode => apply Framed_getPrivMode
  | |- Framed (Spec.Machine.setPrivMode _) => apply Framed_setPrivMode
  | |- Framed (Spec.Machine.fence _ _) => apply Framed_fence
  | |- Framed (Spec.Machine.translate _ _ _) => apply Framed_translate
  | |- Framed Spec.Machine.flushTLB => apply Framed_flushTLB
  | |- Framed Spec.Machine.getCSR_Time => apply Framed_getCSR_Time
  | |- Framed Spec.Machine.getCSR_Cycle => apply Framed_getCSR_Cycle
  | |- Framed Spec.Machine.getCSR_InstRet => apply Framed_getCSR_InstRet
  | |- Framed (Spec.Machine.makeReservation _) => apply Framed_makeReservation
  | |- Framed (Spec.Machine.clearReservation _) => apply Framed_clearReservation
  | |- Framed (Spec.Machine.checkReservation _) => apply Framed_checkReservation
  | |- Framed (leakEvent _) => apply Framed_leakEvent
  | |- Framed (match ?x with _ => _ end) => destruct x; framed
  | |- ?g => idtac "STUCK" g; fail
  end.

Lemma Framed_executeI i : Framed (ExecuteI.execute i : OState RM unit).
Proof. destruct i; gunf; framed. Qed.
Lemma Framed_executeI64 i : Framed (ExecuteI64.execute i : OState RM unit).
Proof. destruct i; gunf; framed. Qed.
Lemma Framed_executeM i : Framed (ExecuteM.execute i : OState RM unit).
Proof. destruct i; gunf; framed. Qed.
Lemma Framed_executeM64 i : Framed (ExecuteM64.execute i : OState RM unit).
Proof. destruct i; gunf; framed. Qed.
Lemma Framed_executeCSR i : Framed (ExecuteCSR.execute i : OState RM unit).
Proof. destruct i; gunf; framed. Qed.
Lemma Framed_execute i : Framed (Execute.execute i : OState RM unit).
Proof.
  destruct i;
    first [ exact (Framed_executeI _) | exact (Framed_executeM _) | exact (Framed_executeI64 _) | exact (Framed_executeM64 _)
          | exact (Framed_executeCSR _) | (gunf; framed) ].
Qed.

Lemma Framed_leakage i : Framed (leakage_of_instr (@Spec.Machine.getRegister (OState RM) (bits 32) _ _ _) i).
Proof. destruct i; gunf; framed. Qed.

Lemma Framed_run1 : Framed (Run.run1 RV32IM : OState RM unit).
Proof.
  unfold Run.run1.
  apply Framed_Bind; [apply Framed_getPC | intros pc].
  apply Framed_Bind; [apply Framed_leakEvent | intros u1].
  apply Framed_Bind; [apply Framed_loadWord | intros inst]. cbv zeta.
  apply Framed_Bind; [apply Framed_leakage | intros le].
  apply Framed_Bind; [apply Framed_leakEvent | intros u2].
  apply Framed_Bind; [apply Framed_execute | intros u3].
  apply Framed_endCycleNormal.
Qed.

Lemma stepf_frame e m m' : stepf m = Some m' -> stepf (addm e m) = Some (addm e m').
Proof.
  unfold stepf. destruct ((Run.run1 RV32IM : OState RM unit) m) as [ [u|] m1 ] eqn:E; intros H; [|discriminate].
  injection H as <-. rewrite (proj2 (Framed_run1 _ _ _ E) e). reflexivity.
Qed.

Lemma stepf_dom m m' : stepf m = Some m' -> keeps m m'.
Proof.
  unfold stepf. destruct ((Run.run1 RV32IM : OState RM unit) m) as [ [u|] m1 ] eqn:E; intros H; [|discriminate].
  injection H as <-. exact (proj1 (Framed_run1 _ _ _ E)).
Qed.
