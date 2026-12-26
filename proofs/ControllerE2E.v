(** Bout en bout : le binaire RV32IM de [ctl_step] (compilateur prouvé de bedrock2), exécuté par la sémantique riscv-coq
    ([Run.run1 RV32IM], machine [Minimal]), revient à l'appelant en écrivant la commande du modèle [Controller.filter] ; l'état
    suivant du chariot reste dans l'invariant et sur la piste.  Théorème : [ctl_step_binary] ; témoin : ControllerWitness.v. *)
From Stdlib Require Import ZArith List String Lia.
Import ListNotations.
Require Import coqutil.Byte coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord coqutil.Tactics.fwd.
Require Import coqutil.Datatypes.PropSet coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.MetricLogging.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array.
Require Import bedrock2.FE310CSemantics.
Require bedrock2.MetricLeakageSemantics bedrock2.SemanticsRelations.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline compiler.MMIO compiler.LowerPipeline.
Require Import compiler.SeparationLogic compiler.Registers compiler.util.Common.
Require compiler.DivisibleBy4 compiler.RunInstruction coqutil.Word.LittleEndianList.
Require compiler.FlatToRiscvCommon.
Require Import riscv.Spec.Decode riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Utility.Monads.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimal.
From AizelinController Require Import Controller ControllerCode CtlStep ControllerSize ControllerMachine.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.
#[local] Existing Instance riscv.Platform.MetricMinimal.IsMetricRiscvMachineWithLeakage.
#[local] Existing Instance riscv.Platform.MetricMinimal.MetricMinimalMetricPrimitivesParams.
#[local] Existing Instance coqutil.Map.SortedListString.map.
#[local] Existing Instance coqutil.Map.SortedListString.ok.

Local Notation word := (bits 32).
(** Mots de 32 bits consécutifs à partir de [a]. *)
Local Notation words a ws := (array scalar32 (bits.of_Z 32 4) a ws).

(** * Le binaire *)
Definition binary_ctl : list byte := instrencode instrs_ctl.
(** Décalage de [ctl_step] dans le binaire. *)
Definition entry_ctl : Z := match map.get (map.of_list finfo_ctl) "ctl_step" with Some z => z | None => -1 end.

Lemma entry_ctl_ok : map.get (map.of_list finfo_ctl) "ctl_step" = Some entry_ctl.
Proof. vm_compute. reflexivity. Qed.

(** Valeurs : 964 octets, point d'entrée au début, 50 mots de pile. *)
Lemma binary_ctl_facts : List.length binary_ctl = 964%nat /\ entry_ctl = 0 /\ req_stack_ctl = 50.
Proof. vm_compute. auto. Qed.

Lemma compile_ctl : compile compile_ext_call fs_ctl = Success (instrs_ctl, finfo_ctl, req_stack_ctl).
Proof. vm_compute. reflexivity. Qed.
Lemma valid_ctl : valid_src_funs fs_ctl = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nodup_ctl : NoDup (map fst fs_ctl).
Proof. cbn [fs_ctl map fst]. repeat constructor; cbn; intuition discriminate. Qed.

(** Toutes les instructions émises sont des instructions RV32IM bien formées. *)
Lemma verify_ctl : Forall (fun i => verify i RV32IM \/ valid_InvalidInstruction i) instrs_ctl.
Proof.
  let r := eval vm_compute in instrs_ctl in change instrs_ctl with r.
  repeat (apply Forall_nil || apply Forall_cons);
    left; (split; [vm_compute; intuition (first [reflexivity | discriminate]) | cbn; auto 8]).
Qed.

(** Les octets du binaire sont la mémoire d'instructions attendue par le compilateur (même énoncé que
    [CompilerInvariant.ptsto_bytes_to_program], sans son contexte de disposition mémoire). *)
Lemma bytes_program (instrs : list Instruction) : forall p : word,
  Zmod.unsigned p mod 4 = 0 -> Forall (fun i => verify i RV32IM \/ valid_InvalidInstruction i) instrs ->
  Lift1Prop.iff1 (ptsto_bytes (mem := mem32) p (instrencode instrs)) (program RV32IM p instrs).
Proof.
  induction instrs as [|i instrs IH]; intros p Hp Hv; [reflexivity|].
  inversion Hv as [|? ? Hi Hrest]; subst.
  unfold program in *. rewrite array_cons.
  rewrite <- IH; [|DivisibleBy4.solve_divisibleBy4|assumption].
  cbn [instrencode flat_map]; fold (instrencode instrs).
  cbv [ptsto_bytes]. rewrite array_append'. Morphisms.f_equiv.
  cbv [ptsto_instr truncated_scalar].
  etransitivity.
  { eapply array1_iff_eq_of_list_word_at; try exact _. rewrite LittleEndianList.length_le_split. lia. }
  rewrite !sep_assoc, !sep_emp_emp, <-sep_emp_True_r; Morphisms.f_equiv; [cancel|].
  apply RunInstruction.iff1_emp. intuition auto.
Qed.

(** * Aucune spécification externe : le code n'appelle aucun [interact] *)
Definition ext0 : @LeakageSemantics.ExtSpec 32 _ mem32 := fun _ _ _ _ _ => False.
Lemma ext0_ok : LeakageSemantics.ext_spec.ok ext0.
Proof.
  split.
  - intros; exfalso; unfold ext0 in *; contradiction.
  - intros t mGive act args post1 post2 H Hx; unfold ext0 in *; exact Hx.
  - intros; unfold ext0 in *; assumption.
Qed.

Lemma compile_ext_call_correct0 : forall resvars extcall argvars,
  @FlatToRiscvCommon.compiles_FlatToRiscv_correctly RV32IM 32 _ regs32 _ compile_ext_call leak_ext_call mem32 _ (OState MRM) _ _ _
    ext0 _ compile_ext_call (FlatImp.SInteract resvars extcall argvars).
Proof.
  intros resvars extcall argvars. unfold FlatToRiscvCommon.compiles_FlatToRiscv_correctly.
  intros e pick ik it imH irH imc post Hexec. exfalso. inversion Hexec; subst.
  unfold ext0 in *; contradiction.
Qed.

(** * Niveau source *)
Lemma ctl_step_call (pick_sp : PickSp) (st l um dm x v un u0 : word) (t : Semantics.trace) (m : mem32) kH :
  words st [x; v; un; u0] m ->
  0 <= Zmod.signed dm < Zmod.signed um -> Zmod.signed um <= 8191 -> 0 <= Zmod.signed l <= 32767 ->
  2 * margin (Zmod.signed um) (Zmod.signed dm) <= Zmod.signed l ->
  safe (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm) (Zmod.signed x, Zmod.signed v) ->
  LeakageSemantics.call (ext_spec := ext0) (pick_sp := pick_sp) (map.of_list fs_ctl) "ctl_step" kH t m [st; l; um; dm]
    (fun _ t' m' rets => rets = [] /\ t' = t /\ exists r : word, words st [x; v; un; r] m' /\
       Zmod.signed r = Controller.filter (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm)
                         (Zmod.signed x, Zmod.signed v) (Zmod.signed un)).
Proof.
  intros Hm HD HU HL Hroom Hsafe.
  destruct (ctl_linked (pick_sp := pick_sp) (ext_spec := ext0) (ext_spec_ok := ext0_ok) (map.of_list fs_ctl)
              eq_refl eq_refl eq_refl eq_refl eq_refl) as [S _].
  eapply LeakageSemantics.weaken_call.
  - eapply (S st l um dm x v un u0 (emp True) kH t m).
    split; [apply sep_emp_True_r; exact Hm|auto].
  - cbv beta. intros k' t' m' rets (Hr & Ht & _ & r & Hm' & Hf).
    split; [exact Hr|]. split; [exact Ht|]. exists r. split; [|exact Hf].
    repeat apply (proj1 (sep_emp_True_r _ _)) in Hm'. exact Hm'.
Qed.

(** * Le compilateur *)
Definition ctl_run (p_funcs stack_hi ret_addr : word) :=
  @compiler_correct_wp 32 _ mem32 _ ext0 _ _ ext0_ok regs32 (OState MRM) _
    (riscv.Platform.MetricMinimal.IsMetricRiscvMachineWithLeakage) (riscv.Platform.MetricMinimal.MetricMinimalMetricPrimitivesParams)
    regs32_ok ctl_PR RV32IM _
    compile_ext_call leak_ext_call compile_ext_call_correct0 ltac:(reflexivity)
    fs_ctl instrs_ctl finfo_ctl req_stack_ctl "ctl_step" p_funcs stack_hi ret_addr entry_ctl valid_ctl compile_ctl.

(** * Octets en mémoire *)
Lemma bytes_map (p : word) (bs : list byte) (m : mem32) : Z.of_nat (List.length bs) <= 2 ^ 32 ->
  ptsto_bytes p bs m -> m = map.of_list_word_at p bs.
Proof. intros Hl H. symmetry. exact (proj1 (array1_iff_eq_of_list_word_at (map := mem32) p bs Hl m) H). Qed.

Lemma bytes_at (p : word) (bs : list byte) (i : Z) : 0 <= i < Z.of_nat (List.length bs) -> Z.of_nat (List.length bs) <= 2 ^ 32 ->
  map.get (map.of_list_word_at (map := mem32) p bs) (Zmod.add p (bits.of_Z 32 i)) <> None.
Proof.
  intros Hi Hl. rewrite map.get_of_list_word_at; try exact _; try lia.
  apply nth_error_Some. replace (Zmod.sub (Zmod.add p (bits.of_Z 32 i)) p) with (bits.of_Z 32 i) by ring.
  rewrite bits.unsigned_of_Z, Z.mod_small by lia. lia.
Qed.

(** * Le théorème sur le binaire *)
(** Forme générale : [bx] est du code supplémentaire en [px] (l'appelant), dont les octets restent exécutables ; la conclusion
    donne de plus ce qu'il faut pour un appel suivant ([nextPc], xaddrs, registres définis, trace de fuite). *)
Theorem ctl_step_binary_ext
  (initial : RM) (p_funcs stack_lo stack_hi ret_addr st l um dm x v un u0 px : word) (bx : list byte) (R : mem32 -> Prop) :
  (ptsto_bytes p_funcs binary_ctl * mem_available stack_lo stack_hi * words st [x; v; un; u0] * R * ptsto_bytes px bx)%sep
    (getMem initial) ->
  Z.of_nat (List.length bx) <= 2 ^ 32 ->
  (forall i, 0 <= i < Z.of_nat (List.length binary_ctl) -> In (Zmod.add p_funcs (bits.of_Z 32 i)) (getXAddrs initial)) ->
  (forall i, 0 <= i < Z.of_nat (List.length bx) -> In (Zmod.add px (bits.of_Z 32 i)) (getXAddrs initial)) ->
  Zmod.unsigned p_funcs mod 4 = 0 ->
  (* Pile : au moins [req_stack_ctl] mots, taille multiple de 4. *)
  4 * req_stack_ctl <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) ->
  Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod 4 = 0 ->
  (* ABI : pc au point d'entrée, ra, sp, a0..a3, les 31 registres définis. *)
  getPc initial = Zmod.add p_funcs (bits.of_Z 32 entry_ctl) ->
  getNextPc initial = Zmod.add (getPc initial) (bits.of_Z 32 4) ->
  map.get (getRegs initial) RegisterNames.ra = Some ret_addr ->
  Zmod.unsigned ret_addr mod 4 = 0 ->
  map.get (getRegs initial) RegisterNames.sp = Some stack_hi ->
  map.get (getRegs initial) 10 = Some st ->
  map.get (getRegs initial) 11 = Some l ->
  map.get (getRegs initial) 12 = Some um ->
  map.get (getRegs initial) 13 = Some dm ->
  (forall r, 0 < r < 32 -> exists w, map.get (getRegs initial) r = Some w) ->
  (* Champ fantôme de riscv-coq (trace de fuite), présent. *)
  getTrace initial <> None ->
  (* Physique : bornes du filtre et état de départ dans l'invariant. *)
  0 <= Zmod.signed dm < Zmod.signed um -> Zmod.signed um <= 8191 -> 0 <= Zmod.signed l <= 32767 ->
  2 * margin (Zmod.signed um) (Zmod.signed dm) <= Zmod.signed l ->
  safe (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm) (Zmod.signed x, Zmod.signed v) ->
  exists (n : nat) (final : RM) (r : word),
    (* [n] pas sans échec, puis retour à l'appelant. *)
    steps n initial = Some final /\
    getPc final = ret_addr /\
    (* La sortie est celle du modèle. *)
    Zmod.signed r = Controller.filter (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm)
                      (Zmod.signed x, Zmod.signed v) (Zmod.signed un) /\
    (ptsto_bytes p_funcs binary_ctl * mem_available stack_lo stack_hi * words st [x; v; un; r] * R * ptsto_bytes px bx)%sep
      (getMem final) /\
    map.only_differ (getRegs initial) reg_class.caller_saved (getRegs final) /\
    getLog final = getLog initial /\
    (* Sûreté : commande admissible, et pour toute perturbation l'état suivant est dans l'invariant et sur la piste. *)
    - Zmod.signed um <= Zmod.signed r <= Zmod.signed um /\
    (forall d, - Zmod.signed dm <= d <= Zmod.signed dm ->
       let s' := plant (Zmod.signed x, Zmod.signed v) (Zmod.signed r) d in
       safe (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm) s' /\ in_track (Zmod.signed l) s') /\
    (* De quoi appeler de nouveau. *)
    getNextPc final = Zmod.add ret_addr (bits.of_Z 32 4) /\
    (forall i, 0 <= i < Z.of_nat (List.length binary_ctl) -> In (Zmod.add p_funcs (bits.of_Z 32 i)) (getXAddrs final)) /\
    (forall i, 0 <= i < Z.of_nat (List.length bx) -> In (Zmod.add px (bits.of_Z 32 i)) (getXAddrs final)) /\
    (forall r, 0 < r < 32 -> exists w, map.get (getRegs final) r = Some w) /\
    getTrace final <> None.
Proof.
  intros Hmem Hbx HX HXx Hpf Hstk Hstkm Hpc Hnpc Hra Hrm Hsp Ha0 Ha1 Ha2 Ha3 Hregs Htr HD HU HL Hroom Hsafe.
  destruct (getTrace initial) as [kL|] eqn:EkL; [clear Htr|congruence].
  (* le code en mémoire, vu comme liste d'instructions *)
  pose proof (bytes_program instrs_ctl p_funcs Hpf verify_ctl) as Hiff.
  unfold binary_ctl in Hmem. seprewrite_in Hiff Hmem.
  assert (Hsplit : (program RV32IM p_funcs instrs_ctl * mem_available stack_lo stack_hi * R * ptsto_bytes px bx *
                     words st [x; v; un; u0])%sep (getMem initial)) by ecancel_assumption.
  destruct Hsplit as (mrest & mH & Hms & Hrest & HW).
  assert (Hlen : Z.of_nat (List.length binary_ctl) <= 2 ^ 32) by (rewrite (proj1 binary_ctl_facts); cbv; discriminate).
  (* le pied mémoire du code contient toutes les adresses du code *)
  assert (Hfoot : forall a, (exists i, 0 <= i < Z.of_nat (List.length binary_ctl) /\ a = Zmod.add p_funcs (bits.of_Z 32 i)) \/
                            (exists i, 0 <= i < Z.of_nat (List.length bx) /\ a = Zmod.add px (bits.of_Z 32 i)) ->
                  forall m, (program RV32IM p_funcs instrs_ctl * ptsto_bytes px bx)%sep m -> map.get m a <> None).
  { intros a Ha m (m1 & m2 & [-> Hd] & H1 & H2).
    apply (proj2 (Hiff _)) in H1. apply (bytes_map _ _ _ Hlen) in H1. apply (bytes_map _ _ _ Hbx) in H2.
    rewrite map.get_putmany_dec. destruct (map.get m2 a) eqn:E2; [discriminate|].
    destruct Ha as [(i & Hi & ->)|(i & Hi & ->)].
    - rewrite H1. apply bytes_at; assumption.
    - exfalso. rewrite H2 in E2. exact (bytes_at px bx i Hi Hbx E2). }
  assert (Hmok : machine_ok (iset := RV32IM) p_funcs stack_lo stack_hi instrs_ctl mH R (ptsto_bytes px bx)
                   (mkMetricRiscvMachine initial riscv.Platform.MetricLogging.EmptyMetricLog)).
  { unfold machine_ok; cbn [getMachine getMem getXAddrs getPc getNextPc getRegs].
    split.
    { exists mrest, mH. split; [exact Hms|]. split; [exact Hrest|reflexivity]. }
    split.
    { intros a Ha. unfold of_list, elem_of.
      assert (Hc : (program RV32IM p_funcs instrs_ctl * ptsto_bytes px bx)%sep
                     (map.putmany (map.of_list_word_at p_funcs binary_ctl) (map.of_list_word_at px bx))).
      { 
        assert (Hcode : (program RV32IM p_funcs instrs_ctl * ptsto_bytes px bx * (mem_available stack_lo stack_hi * R *
                          words st [x; v; un; u0]))%sep (getMem initial)) by (ecancel_assumption).
        destruct Hcode as (mC & mD & _ & (mc & mx & [_ Hdis] & Hp & Hx) & _).
        exists mc, mx. pose proof (bytes_map _ _ _ Hlen (proj2 (Hiff _) Hp)) as E1.
        pose proof (bytes_map _ _ _ Hbx Hx) as E2. subst mc mx.
        split; [split; [reflexivity|exact Hdis]|split; assumption]. }
      destruct (Ha _ Hc) as [by_ Hb]. rewrite map.get_putmany_dec in Hb.
      destruct (map.get (map.of_list_word_at (map := mem32) px bx) a) eqn:E2.
      - rewrite map.get_of_list_word_at in E2; try exact _; try lia.
        pose proof (proj1 (nth_error_Some bx (Z.to_nat (Zmod.unsigned (Zmod.sub a px))))
                      ltac:(rewrite E2; discriminate)) as Hlt.
        pose proof (bits.unsigned_range (Zmod.sub a px) ltac:(lia)) as Hpos.
        specialize (HXx (Zmod.unsigned (Zmod.sub a px)) ltac:(lia)).
        replace (Zmod.add px (bits.of_Z 32 (Zmod.unsigned (Zmod.sub a px)))) with a in HXx; [exact HXx|].
        rewrite Zmod.of_Z_unsigned. ring.
      - rewrite map.get_of_list_word_at in Hb; try exact _; try lia.
        pose proof (proj1 (nth_error_Some binary_ctl (Z.to_nat (Zmod.unsigned (Zmod.sub a p_funcs))))
                      ltac:(rewrite Hb; discriminate)) as Hlt.
        pose proof (bits.unsigned_range (Zmod.sub a p_funcs) ltac:(lia)) as Hpos.
        specialize (HX (Zmod.unsigned (Zmod.sub a p_funcs)) ltac:(lia)).
        replace (Zmod.add p_funcs (bits.of_Z 32 (Zmod.unsigned (Zmod.sub a p_funcs)))) with a in HX; [exact HX|].
        rewrite Zmod.of_Z_unsigned. ring. }
    split.
    { rewrite Hpc, (proj1 (proj2 binary_ctl_facts)). change (bits.of_Z 32 0) with (@Zmod.zero (2 ^ 32)).
      rewrite Zmod.add_0_r. exact Hpf. }
    split; [exact Hnpc|].
    split; [exact Hregs|].
    split; [exact Hsp|exact I]. }
  destruct (ctl_run p_funcs stack_hi ret_addr nil kL) as (f & pick_sp & Run).
  pose proof (ctl_step_call pick_sp st l um dm x v un u0 (getLog initial) mH nil HW HD HU HL Hroom Hsafe) as Hcall.
  assert (Hcall' := SemanticsRelations.metricleakage_to_leakage_call _ _ _ _ _ _ _ Hcall).
  assert (Hargs : arg_regs_contain (getRegs initial) [st; l; um; dm]).
  { unfold arg_regs_contain. cbn [List.length]. let a := eval vm_compute in (List.firstn 4 (reg_class.all reg_class.arg))
      in change (List.firstn 4 (reg_class.all reg_class.arg)) with a.
    unfold map.getmany_of_list. cbn [List.map]. rewrite Ha0, Ha1, Ha2, Ha3. reflexivity. }
  assert (Hdiv : req_stack_ctl <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) / Memory.bytes_per_word 32).
  { change (Memory.bytes_per_word 32) with 4. apply Z.div_le_lower_bound; lia. }
  specialize (Run (getLog initial) mH [st; l; um; dm] bedrock2.MetricLogging.EmptyMetricLog _ _ stack_lo R (ptsto_bytes px bx)
                (mkMetricRiscvMachine initial riscv.Platform.MetricLogging.EmptyMetricLog)
                nodup_ctl (Hcall' _) entry_ctl_ok Hdiv Hstkm Hpc Hra Hrm Hargs eq_refl EkL eq_refl Hmok).
  apply runsTo_steps in Run.
  destruct Run as (n & mf & Hsteps & kH' & mH' & retvals & _ & (mc' & _ & Hpost) & Htrf & Hod & Hpcf & Hfin).
  destruct Hpost as (_ & Hlog & r & HW' & Hr).
  exists n, (getMachine mf), r.
  split; [exact Hsteps|]. split; [exact Hpcf|]. split; [exact Hr|].
  destruct Hfin as ((mrest' & mH'' & Hms' & Hrest' & <-) & HXf & _ & Hnpf & Hrf & _).
  assert (Hf : (program RV32IM p_funcs instrs_ctl * mem_available stack_lo stack_hi * R * ptsto_bytes px bx *
                 words st [x; v; un; r])%sep (getMem (getMachine mf))) by (exists mrest', mH'; auto).
  assert (Hxf : forall a, (exists i, 0 <= i < Z.of_nat (List.length binary_ctl) /\ a = Zmod.add p_funcs (bits.of_Z 32 i)) \/
                  (exists i, 0 <= i < Z.of_nat (List.length bx) /\ a = Zmod.add px (bits.of_Z 32 i)) ->
                In a (getXAddrs (getMachine mf))).
  { intros a Ha. apply HXf. intros m Hm. pose proof (Hfoot a Ha m Hm) as G.
    destruct (map.get m a) as [b0|] eqn:E; [exists b0; reflexivity|contradiction]. }
  split. { unfold binary_ctl. seprewrite Hiff. ecancel_assumption. }
  split; [exact Hod|]. split; [exact Hlog|].
  split; [rewrite Hr; apply filter_bound; lia|].
  split.
  { intros d Hd s'.
  assert (Hs' : safe (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm) s').
  { unfold s'. rewrite Hr. apply filter_safe; try lia; assumption. }
  split; [exact Hs'|]. apply (safe_in_track _ (Zmod.signed um) (Zmod.signed dm)); [lia|exact Hs'].
  }
  split; [rewrite <- Hpcf; exact Hnpf|].
  split; [intros i Hi; apply Hxf; left; exists i; auto|].
  split; [intros i Hi; apply Hxf; right; exists i; auto|].
  split; [exact Hrf|]. rewrite Htrf. discriminate.
Qed.

(** Le théorème sur le binaire seul (sans code appelant). *)
Theorem ctl_step_binary
  (initial : RM) (p_funcs stack_lo stack_hi ret_addr st l um dm x v un u0 : word) (R : mem32 -> Prop) :
  (* Mémoire : le binaire à [p_funcs], la pile, les 4 mots de [st] et le reste [R], deux à deux disjoints. *)
  (ptsto_bytes p_funcs binary_ctl * mem_available stack_lo stack_hi * words st [x; v; un; u0] * R)%sep (getMem initial) ->
  (* Chargement : le code est exécutable et aligné. *)
  (forall i, 0 <= i < Z.of_nat (List.length binary_ctl) -> In (Zmod.add p_funcs (bits.of_Z 32 i)) (getXAddrs initial)) ->
  Zmod.unsigned p_funcs mod 4 = 0 ->
  (* Pile : au moins [req_stack_ctl] mots, taille multiple de 4. *)
  4 * req_stack_ctl <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) ->
  Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod 4 = 0 ->
  (* ABI : pc au point d'entrée, ra, sp, a0..a3, les 31 registres définis. *)
  getPc initial = Zmod.add p_funcs (bits.of_Z 32 entry_ctl) ->
  getNextPc initial = Zmod.add (getPc initial) (bits.of_Z 32 4) ->
  map.get (getRegs initial) RegisterNames.ra = Some ret_addr ->
  Zmod.unsigned ret_addr mod 4 = 0 ->
  map.get (getRegs initial) RegisterNames.sp = Some stack_hi ->
  map.get (getRegs initial) 10 = Some st ->
  map.get (getRegs initial) 11 = Some l ->
  map.get (getRegs initial) 12 = Some um ->
  map.get (getRegs initial) 13 = Some dm ->
  (forall r, 0 < r < 32 -> exists w, map.get (getRegs initial) r = Some w) ->
  (* Champ fantôme de riscv-coq (trace de fuite), présent. *)
  getTrace initial <> None ->
  (* Physique : bornes du filtre et état de départ dans l'invariant. *)
  0 <= Zmod.signed dm < Zmod.signed um -> Zmod.signed um <= 8191 -> 0 <= Zmod.signed l <= 32767 ->
  2 * margin (Zmod.signed um) (Zmod.signed dm) <= Zmod.signed l ->
  safe (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm) (Zmod.signed x, Zmod.signed v) ->
  exists (n : nat) (final : RM) (r : word),
    (* [n] pas sans échec, puis retour à l'appelant. *)
    steps n initial = Some final /\
    getPc final = ret_addr /\
    (* La sortie est celle du modèle. *)
    Zmod.signed r = Controller.filter (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm)
                      (Zmod.signed x, Zmod.signed v) (Zmod.signed un) /\
    (ptsto_bytes p_funcs binary_ctl * mem_available stack_lo stack_hi * words st [x; v; un; r] * R)%sep (getMem final) /\
    map.only_differ (getRegs initial) reg_class.caller_saved (getRegs final) /\
    getLog final = getLog initial /\
    (* Sûreté : commande admissible, et pour toute perturbation l'état suivant est dans l'invariant et sur la piste. *)
    - Zmod.signed um <= Zmod.signed r <= Zmod.signed um /\
    (forall d, - Zmod.signed dm <= d <= Zmod.signed dm ->
       let s' := plant (Zmod.signed x, Zmod.signed v) (Zmod.signed r) d in
       safe (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm) s' /\ in_track (Zmod.signed l) s').
Proof.
  intros Hmem HX Hpf Hstk Hstkm Hpc Hnpc Hra Hrm Hsp Ha0 Ha1 Ha2 Ha3 Hregs Htr HD HU HL Hroom Hsafe.
  assert (Hmem' : (ptsto_bytes p_funcs binary_ctl * mem_available stack_lo stack_hi * words st [x; v; un; u0] * R *
                    ptsto_bytes p_funcs [])%sep (getMem initial))
    by exact (proj2 (sep_emp_True_r _ _) Hmem).
  destruct (ctl_step_binary_ext initial p_funcs stack_lo stack_hi ret_addr st l um dm x v un u0 p_funcs [] R Hmem'
              ltac:(cbn; lia) HX ltac:(cbn; intros; lia) Hpf Hstk Hstkm Hpc Hnpc Hra Hrm Hsp Ha0 Ha1 Ha2 Ha3 Hregs Htr HD HU HL
              Hroom Hsafe) as (n & final & r & Hs & Hpcf & Hr & Hm & Hod & Hlog & Hb & Hsf & _).
  exists n, final, r.
  split; [exact Hs|]. split; [exact Hpcf|]. split; [exact Hr|].
  split; [exact (proj1 (sep_emp_True_r _ _) Hm)|].
  split; [exact Hod|]. split; [exact Hlog|]. split; [exact Hb|exact Hsf].
Qed.

Print Assumptions ctl_step_binary.
