(** Conformité des fonctions de src/ControllerCode.v au modèle spec/Controller.v (mots signés de 32 bits). *)
Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface coqutil.Map.Properties bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties coqutil.Byte.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String Bool.
Import ListNotations.
From AizelinController Require Import Controller ControllerCode Tactics.
Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope Z_scope.

Local Notation word := (bits 32).

(** * Mots signés *)
Lemma sg_of_Z z : -2147483648 <= z < 2147483648 -> Zmod.signed (bits.of_Z 32 z) = z.
Proof.
  intros H. apply Zmod.signed_of_Z_small. change (2 ^ 32) with 4294967296. change (Z.rem 4294967296 2) with 0. lia.
Qed.

Lemma sg_range (a : word) : -2147483648 <= Zmod.signed a < 2147483648.
Proof. pose proof (bits.signed_range' a ltac:(lia)) as H. change (2 ^ (32 - 1)) with 2147483648 in H. exact H. Qed.

Lemma sg_add (a b : word) : -2147483648 <= Zmod.signed a + Zmod.signed b < 2147483648 ->
  Zmod.signed (Zmod.add a b) = Zmod.signed a + Zmod.signed b.
Proof. intros H. rewrite Zmod.signed_add, <- Zmod.signed_of_Z. exact (sg_of_Z _ H). Qed.

Lemma sg_sub (a b : word) : -2147483648 <= Zmod.signed a - Zmod.signed b < 2147483648 ->
  Zmod.signed (Zmod.sub a b) = Zmod.signed a - Zmod.signed b.
Proof. intros H. rewrite Zmod.signed_sub, <- Zmod.signed_of_Z. exact (sg_of_Z _ H). Qed.

Lemma sg_0 : Zmod.signed (bits.of_Z 32 0) = 0. Proof. reflexivity. Qed.

Lemma sg_opp (a : word) : -2147483648 < Zmod.signed a ->
  Zmod.signed (Zmod.sub (bits.of_Z 32 0) a) = - Zmod.signed a.
Proof. intros H. pose proof (sg_range a). rewrite sg_sub; rewrite sg_0; lia. Qed.

(** Une comparaison vaut 1 ou 0. *)
Lemma cond_nz (c : bool) : Zmod.unsigned (if c then (Zmod.one : word) else Zmod.zero) <> 0 -> c = true.
Proof. destruct c; [reflexivity|]. intros H. exfalso. apply H. reflexivity. Qed.
Lemma cond_z (c : bool) : Zmod.unsigned (if c then (Zmod.one : word) else Zmod.zero) = 0 -> c = false.
Proof. destruct c; [|reflexivity]. vm_compute. discriminate. Qed.

(** * Arithmétique du modèle *)
Lemma dist_nonpos U D w : D < U -> w <= 0 -> dist U D w = 0.
Proof. intros H Hw. apply dist_small; [exact H|]. unfold brake. lia. Qed.

Lemma dist_sq U D w : D < U -> 2 * dist U D w <= w * w.
Proof.
  intros H. destruct (Z_le_gt_dec w 0) as [Hw|Hw].
  - rewrite dist_nonpos by assumption. pose proof (Z.square_nonneg w). lia.
  - unfold dist, brake. rewrite Z.max_r by lia. set (b := U - D). assert (Hb : 0 < b) by (unfold b; lia).
    pose proof (Z.div_pos w b ltac:(lia) Hb) as Hn. set (n := w / b) in *.
    assert (E : (n * (n + 1)) mod 2 = 0).
    { rewrite Z.mul_mod by lia. rewrite (Z.add_mod n 1) by lia. pose proof (Z.mod_pos_bound n 2 ltac:(lia)).
      assert (n mod 2 = 0 \/ n mod 2 = 1) as [->| ->] by lia; reflexivity. }
    pose proof (Z.div_mod (n * (n + 1)) 2 ltac:(lia)) as E2. rewrite E in E2.
    set (h := n * (n + 1) / 2) in *. pose proof (Z.square_nonneg (w - n)). nia.
Qed.

(** Le calcul en mots de la distance d'arrêt ([n * w] peut dépasser 2^31 : le résultat modulo 2^32 reste exact). *)
Lemma dist_word U D (w b : word) : Zmod.signed b = U - D -> 0 < Zmod.signed b -> 0 < Zmod.signed w < 65536 ->
  Zmod.signed (Zmod.sub (Zmod.mul (Zmod.udiv w b) w)
     (Zmod.mul b (Semantics.sru (Zmod.mul (Zmod.udiv w b) (Zmod.add (Zmod.udiv w b) (bits.of_Z 32 1))) (bits.of_Z 32 1))))
  = dist U D (Zmod.signed w).
Proof.
  intros Hbr Hb Hw.
  assert (HDU : D < U) by lia.
  pose proof (dist_nonneg U D HDU (Zmod.signed w)) as Hd0.
  pose proof (dist_sq U D (Zmod.signed w) HDU) as Hd1.
  assert (Hsq : Zmod.signed w * Zmod.signed w <= 65535 * 65535) by nia.
  assert (Uw : Zmod.unsigned w = Zmod.signed w) by (apply Zmod.unsigned_pos; lia).
  assert (Ub : Zmod.unsigned b = Zmod.signed b) by (apply Zmod.unsigned_pos; lia).
  set (q := Zmod.signed w / Zmod.signed b).
  assert (Hq : 0 <= q <= Zmod.signed w).
  { unfold q. split; [apply Z.div_pos; lia|]. apply Z.div_le_upper_bound; [lia|nia]. }
  assert (Un : Zmod.unsigned (Zmod.udiv w b) = q).
  { rewrite Zmod.unsigned_udiv_nonneg by (rewrite ?Ub; lia). rewrite Uw, Ub. reflexivity. }
  assert (Un1 : Zmod.unsigned (Zmod.add (Zmod.udiv w b) (bits.of_Z 32 1)) = q + 1).
  { rewrite Zmod.unsigned_add, Un, bits.unsigned_of_Z. change (1 mod 2 ^ 32) with 1. apply Z.mod_small. lia. }
  assert (Up : Zmod.unsigned (Zmod.mul (Zmod.udiv w b) (Zmod.add (Zmod.udiv w b) (bits.of_Z 32 1))) = q * (q + 1)).
  { rewrite Zmod.unsigned_mul, Un, Un1. apply Z.mod_small. assert (q * (q + 1) <= 65535 * 65536) by nia. split; [nia|]. lia. }
  assert (Uh : Zmod.unsigned (Semantics.sru (Zmod.mul (Zmod.udiv w b) (Zmod.add (Zmod.udiv w b) (bits.of_Z 32 1))) (bits.of_Z 32 1))
               = q * (q + 1) / 2).
  { rewrite unsigned_sru_shamtZ by lia. rewrite Up. rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
  assert (Ed : dist U D (Zmod.signed w) = q * Zmod.signed w - Zmod.signed b * (q * (q + 1) / 2)).
  { unfold dist, brake. rewrite Z.max_r by lia. rewrite <- Hbr. reflexivity. }
  assert (Uz : Zmod.unsigned (Zmod.sub (Zmod.mul (Zmod.udiv w b) w)
     (Zmod.mul b (Semantics.sru (Zmod.mul (Zmod.udiv w b) (Zmod.add (Zmod.udiv w b) (bits.of_Z 32 1))) (bits.of_Z 32 1))))
     = dist U D (Zmod.signed w)).
  { rewrite Zmod.unsigned_sub, !Zmod.unsigned_mul, Uh, Un, Uw, Ub, <- Zminus_mod, <- Ed. apply Z.mod_small.
    lia. }
  rewrite Zmod.signed_small; rewrite Uz; [reflexivity|]. lia.
Qed.

(** La garde du code (deux comparaisons) est celle du modèle (quatre). *)
Lemma okb_two L U D x v r : 0 <= D -> D < U ->
  okb L U D (x, v) r = (x + (v + r + D) + dist U D (v + r + D) <=? L) && (dist U D (- (v + r - D)) <=? x + (v + r - D)).
Proof.
  intros HD HU.
  replace (v + r - D) with (v + r + - D) by lia.
  unfold okb, safeb, plant.
  pose proof (dist_mono U D HU (- (v + r + D)) (- (v + r + - D)) ltac:(lia)).
  pose proof (dist_mono U D HU (v + r + - D) (v + r + D) ltac:(lia)).
  destruct (Z.leb_spec (x + (v + r + D) + dist U D (v + r + D)) L);
    destruct (Z.leb_spec (dist U D (- (v + r + - D))) (x + (v + r + - D))); cbn [andb];
    repeat (match goal with |- context [?a <=? ?c] => destruct (Z.leb_spec a c); cbn [andb]; try lia end); reflexivity.
Qed.

Lemma safe_vbound L U D x v : 0 <= D -> D < U -> safe L U D (x, v) -> - (L + (U - D)) <= v <= L + (U - D).
Proof.
  intros HD HU [H1 H2].
  pose proof (dist_nonneg U D HU v). pose proof (dist_nonneg U D HU (- v)).
  assert (K : forall y, dist U D y <= L -> 0 <= L -> y <= L + (U - D)).
  { intros y Hy HL. destruct (Z_lt_ge_dec y (brake U D)) as [C|C]; unfold brake in C; [lia|].
    rewrite (dist_rec U D HU) in Hy by (unfold brake; lia). unfold brake in Hy.
    pose proof (dist_nonneg U D HU (y - (U - D))). lia. }
  assert (dist U D v <= L) by lia. assert (dist U D (- v) <= L) by lia.
  pose proof (K v ltac:(lia) ltac:(lia)). pose proof (K (- v) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma dist_bound U D w : D < U -> -57339 <= w <= 57339 -> 0 <= dist U D w <= 1643880460.
Proof.
  intros H Hw. pose proof (dist_nonneg U D H w). pose proof (dist_sq U D w H).
  assert (w * w <= 57339 * 57339) by nia. lia.
Qed.

Ltac subst_lets := repeat match goal with x := _ : word |- _ => subst x end.

Section WithParameters.
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.
  (* Le code n'appelle aucun [interact] : les preuves valent pour toute spécification externe. *)
  Context {ext_spec: LeakageSemantics.ExtSpec} {ext_spec_ok: LeakageSemantics.ext_spec.ok ext_spec}.

  (** Tableau de mots de 32 bits. *)
  Local Notation words a ws := (array scalar32 (bits.of_Z 32 4) a ws).

  Lemma addr_add (a : word) (i j : Z) :
    Zmod.add (Zmod.add a (bits.of_Z 32 i)) (bits.of_Z 32 j) = Zmod.add a (bits.of_Z 32 (i + j)).
  Proof.
    apply Zmod.unsigned_inj. rewrite !Zmod.unsigned_add, !bits.unsigned_of_Z.
    repeat (first [rewrite Z.add_mod_idemp_r by lia | rewrite Z.add_mod_idemp_l by lia]).
    f_equal. lia.
  Qed.

  Lemma words4 (a w0 w1 w2 w3 : word) :
    Lift1Prop.iff1 (words a [w0; w1; w2; w3])
      (sep (scalar32 a w0) (sep (scalar32 (Zmod.add a (bits.of_Z 32 4)) w1)
        (sep (scalar32 (Zmod.add a (bits.of_Z 32 8)) w2) (scalar32 (Zmod.add a (bits.of_Z 32 12)) w3)))).
  Proof.
    rewrite !array_cons, array_nil. rewrite !addr_add. cbn [Z.add Pos.add]. rewrite sep_emp_True_r. reflexivity.
  Qed.

  Global Instance spec_of_ctl_dist : spec_of "ctl_dist" :=
    fnspec! "ctl_dist" (w b : word) ~> s,
    { requires k0 tr m := 0 < Zmod.signed b /\ -65536 < Zmod.signed w < 65536;
      ensures K T M := M = m /\ T = tr /\ (exists k', K = k' ++ k0) /\
        forall U D, Zmod.signed b = U - D -> Zmod.signed s = dist U D (Zmod.signed w) }.

  Lemma ctl_dist_ok : program_logic_goal_for_function! ctl_dist.
  Proof.
    repeat straightline.
    hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv.
    - apply cond_nz, Z.ltb_lt in Hv. change (Zmod.signed (Zmod.of_Z (2 ^ 32) 0)) with 0 in Hv.
      repeat straightline.
      split; [close_trace|]. intros U D Hbr. subst s n. apply (dist_word U D); [exact Hbr|assumption|lia].
    - apply cond_z, Z.ltb_ge in Hv. change (Zmod.signed (Zmod.of_Z (2 ^ 32) 0)) with 0 in Hv.
      repeat straightline.
      split; [close_trace|]. intros U D Hbr. subst s. rewrite dist_nonpos by lia. reflexivity.
  Qed.

  Global Instance spec_of_ctl_sat : spec_of "ctl_sat" :=
    fnspec! "ctl_sat" (c u : word) ~> r,
    { requires k0 tr m := 0 <= Zmod.signed u;
      ensures K T M := M = m /\ T = tr /\ (exists k', K = k' ++ k0) /\
        Zmod.signed r = sat (Zmod.signed u) (Zmod.signed c) }.

  Lemma ctl_sat_ok : program_logic_goal_for_function! ctl_sat.
  Proof.
    repeat straightline.
    pose proof (sg_range u).
    hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv;
      [apply cond_nz, Z.ltb_lt in Hv | apply cond_z, Z.ltb_ge in Hv];
      repeat straightline;
      (hnf; eexists; eexists; split; [repeat straightline|]; split; intros Hv2;
       [apply cond_nz, Z.ltb_lt in Hv2 | apply cond_z, Z.ltb_ge in Hv2]);
      repeat straightline.
    all: split; [close_trace|]; subst_lets; rewrite ?sg_opp in * by lia; unfold sat; lia.
  Qed.

  Global Instance spec_of_ctl_ok : spec_of "ctl_ok" :=
    fnspec! "ctl_ok" (x v r l um dm : word) ~> ok,
    { requires k0 tr m := 0 <= Zmod.signed dm < Zmod.signed um /\ Zmod.signed um <= 8191 /\
        -32767 <= Zmod.signed x <= 32767 /\ -40958 <= Zmod.signed v <= 40958 /\
        - Zmod.signed um <= Zmod.signed r <= Zmod.signed um;
      ensures K T M := M = m /\ T = tr /\ (exists k', K = k' ++ k0) /\
        Zmod.signed ok = Z.b2z (okb (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm)
                                  (Zmod.signed x, Zmod.signed v) (Zmod.signed r)) }.

  Lemma ctl_ok_ok : program_logic_goal_for_function! ctl_ok.
  Proof.
    repeat straightline.
    assert (Eb : Zmod.signed b = Zmod.signed um - Zmod.signed dm) by (subst b; rewrite sg_sub; lia).
    assert (Ew : Zmod.signed w = Zmod.signed v + Zmod.signed r + Zmod.signed dm).
    { subst w. rewrite (sg_add (Zmod.add v r)); rewrite (sg_add v r); lia. }
    straightline_call.
    { lia. }
    cbv [Basics.impl]; intros (s1 & -> & -> & -> & (k1 & ->) & Hs1).
    specialize (Hs1 _ _ Eb). rewrite Ew in Hs1.
    assert (Ew2 : Zmod.signed (Zmod.sub (Zmod.add v r) dm) = Zmod.signed v + Zmod.signed r - Zmod.signed dm).
    { rewrite (sg_sub (Zmod.add v r)); rewrite (sg_add v r); lia. }
    assert (Eow2 : Zmod.signed (Zmod.sub (bits.of_Z 32 0) (Zmod.sub (Zmod.add v r) dm))
                   = - (Zmod.signed v + Zmod.signed r - Zmod.signed dm)) by (rewrite sg_opp; lia).
    pose proof (dist_bound (Zmod.signed um) (Zmod.signed dm) (Zmod.signed v + Zmod.signed r + Zmod.signed dm)
                  ltac:(lia) ltac:(lia)) as Hd1.
    assert (Exws : Zmod.signed (Zmod.add (Zmod.add x w) s1) = Zmod.signed x + (Zmod.signed v + Zmod.signed r + Zmod.signed dm)
                   + dist (Zmod.signed um) (Zmod.signed dm) (Zmod.signed v + Zmod.signed r + Zmod.signed dm)).
    { rewrite (sg_add (Zmod.add x w)); rewrite (sg_add x w); lia. }
    assert (Exw2 : Zmod.signed (Zmod.add x (Zmod.sub (Zmod.add v r) dm))
                   = Zmod.signed x + (Zmod.signed v + Zmod.signed r - Zmod.signed dm)).
    { rewrite (sg_add x); lia. }
    repeat straightline.
    hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv;
      [apply cond_nz, Z.ltb_lt in Hv | apply cond_z, Z.ltb_ge in Hv]; rewrite Exws in Hv;
      repeat straightline;
      (straightline_call; [ subst_lets; rewrite ?Eow2; lia | ];
       cbv [Basics.impl]; intros (s2 & -> & -> & -> & (k2 & ->) & Hs2);
       specialize (Hs2 _ _ Eb); subst_lets; rewrite Eow2 in Hs2;
       repeat straightline;
       hnf; eexists; eexists; split; [repeat straightline|]; split; intros Hv2;
       [apply cond_nz, Z.ltb_lt in Hv2 | apply cond_z, Z.ltb_ge in Hv2]; rewrite Exw2, Hs2 in Hv2;
       repeat straightline).
    all: split; [close_trace|]; subst_lets; rewrite okb_two by lia.
    all: destruct (Z.leb_spec (Zmod.signed x + (Zmod.signed v + Zmod.signed r + Zmod.signed dm)
             + dist (Zmod.signed um) (Zmod.signed dm) (Zmod.signed v + Zmod.signed r + Zmod.signed dm)) (Zmod.signed l));
         destruct (Z.leb_spec (dist (Zmod.signed um) (Zmod.signed dm) (- (Zmod.signed v + Zmod.signed r - Zmod.signed dm)))
             (Zmod.signed x + (Zmod.signed v + Zmod.signed r - Zmod.signed dm)));
         cbn [andb Z.b2z]; first [reflexivity | lia].
  Qed.

  Global Instance spec_of_ctl_cmd : spec_of "ctl_cmd" :=
    fnspec! "ctl_cmd" (x v un l um dm : word) ~> r,
    { requires k0 tr m := 0 <= Zmod.signed dm < Zmod.signed um /\ Zmod.signed um <= 8191 /\
        0 <= Zmod.signed l <= 32767 /\ 2 * margin (Zmod.signed um) (Zmod.signed dm) <= Zmod.signed l /\
        safe (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm) (Zmod.signed x, Zmod.signed v);
      ensures K T M := M = m /\ T = tr /\ (exists k', K = k' ++ k0) /\
        Zmod.signed r = Controller.filter (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm)
                          (Zmod.signed x, Zmod.signed v) (Zmod.signed un) }.

  Lemma ctl_cmd_ok : program_logic_goal_for_function! ctl_cmd.
  Proof.
    repeat straightline.
    match goal with Hs : safe _ _ _ _ |- _ => rename Hs into Hsafe end.
    pose proof (safe_vbound _ (Zmod.signed um) (Zmod.signed dm) _ _ ltac:(lia) ltac:(lia) Hsafe) as Hv.
    pose proof (safe_in_track _ (Zmod.signed um) (Zmod.signed dm) ltac:(lia) _ Hsafe) as Hx.
    unfold in_track in Hx; cbn [fst] in Hx.
    straightline_call.
    { lia. }
    cbv [Basics.impl]; intros (r1 & -> & -> & -> & (k1 & ->) & Hr1).
    pose proof (sat_bound (Zmod.signed um) (Zmod.signed dm) ltac:(lia) ltac:(lia) (Zmod.signed un)) as Hsat.
    rewrite <- Hr1 in Hsat.
    repeat straightline.
    straightline_call.
    { repeat split; lia. }
    cbv [Basics.impl]; intros (ok1 & -> & -> & -> & (k2 & ->) & Hok).
    rewrite Hr1 in Hok.
    repeat straightline.
    assert (Exx : Zmod.signed (Zmod.add x x) = 2 * Zmod.signed x) by (rewrite sg_add; lia).
    assert (Et1 : Zmod.signed (Zmod.sub (Zmod.sub (bits.of_Z 32 0) dm) v) = - Zmod.signed dm - Zmod.signed v).
    { rewrite (sg_sub (Zmod.sub (bits.of_Z 32 0) dm)); rewrite (sg_opp dm); lia. }
    assert (Et2 : Zmod.signed (Zmod.sub dm v) = Zmod.signed dm - Zmod.signed v) by (rewrite sg_sub; lia).
    hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hc.
    - apply cond_nz, Zmod.eqb_eq in Hc. rewrite Hc in Hok.
      destruct (okb (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm) (Zmod.signed x, Zmod.signed v)
                  (sat (Zmod.signed um) (Zmod.signed un))) eqn:E; [discriminate Hok|].
      repeat straightline.
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hl;
        [apply cond_nz, Z.ltb_lt in Hl | apply cond_z, Z.ltb_ge in Hl]; rewrite Exx in Hl;
        repeat straightline;
        (straightline_call; [lia|]);
        cbv [Basics.impl]; intros (r2 & -> & -> & -> & (k3 & ->) & Hr2);
        repeat straightline;
        (split; [close_trace|]);
        unfold Controller.filter; rewrite E; unfold backup, target;
        destruct (Z.ltb_spec (Zmod.signed l) (2 * Zmod.signed x)); try lia;
        subst_lets; rewrite ?Et1, ?Et2 in Hr2; exact Hr2.
    - apply cond_z in Hc.
      assert (E : okb (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm) (Zmod.signed x, Zmod.signed v)
                  (sat (Zmod.signed um) (Zmod.signed un)) = true).
      { destruct (okb (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm) (Zmod.signed x, Zmod.signed v)
                  (sat (Zmod.signed um) (Zmod.signed un))); [reflexivity|].
        assert (ok1 = bits.of_Z 32 0) as Hz by (apply Zmod.signed_inj; exact Hok).
        rewrite Hz, Zmod.eqb_refl in Hc. discriminate Hc. }
      repeat straightline.
      split; [close_trace|]. unfold Controller.filter. rewrite E. exact Hr1.
  Qed.

  Global Instance spec_of_ctl_step : spec_of "ctl_step" :=
    fnspec! "ctl_step" (st l um dm : word) / (x v un u0 : word) R,
    { requires k0 tr m := m =* words st [x; v; un; u0] * R /\
        0 <= Zmod.signed dm < Zmod.signed um /\ Zmod.signed um <= 8191 /\
        0 <= Zmod.signed l <= 32767 /\ 2 * margin (Zmod.signed um) (Zmod.signed dm) <= Zmod.signed l /\
        safe (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm) (Zmod.signed x, Zmod.signed v);
      ensures K T M := T = tr /\ (exists k', K = k' ++ k0) /\
        exists r : word, M =* words st [x; v; un; r] * R /\
          Zmod.signed r = Controller.filter (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm)
                            (Zmod.signed x, Zmod.signed v) (Zmod.signed un) }.

  Lemma ctl_step_ok : program_logic_goal_for_function! ctl_step.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in words4 Hm.
    repeat straightline.
    straightline_call.
    { repeat (match goal with |- _ /\ _ => split end); try assumption; lia. }
    cbv [Basics.impl]; intros (r & -> & -> & -> & (k1 & ->) & Hr).
    repeat straightline.
    split; [close_trace|].
    eexists. split; [|exact Hr].
    coqutil.Map.SeparationLogic.seprewrite words4. ecancel_assumption.
  Qed.

  (** Corollaire : la commande écrite est admissible et tout état suivant reste dans l'invariant et sur la piste. *)
  Definition spec_of_ctl_step_safe : spec_of "ctl_step" :=
    fnspec! "ctl_step" (st l um dm : word) / (x v un u0 : word) R,
    { requires k0 tr m := m =* words st [x; v; un; u0] * R /\
        0 <= Zmod.signed dm < Zmod.signed um /\ Zmod.signed um <= 8191 /\
        0 <= Zmod.signed l <= 32767 /\ 2 * margin (Zmod.signed um) (Zmod.signed dm) <= Zmod.signed l /\
        safe (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm) (Zmod.signed x, Zmod.signed v);
      ensures K T M := T = tr /\ (exists k', K = k' ++ k0) /\
        exists r : word, M =* words st [x; v; un; r] * R /\
          - Zmod.signed um <= Zmod.signed r <= Zmod.signed um /\
          forall d, - Zmod.signed dm <= d <= Zmod.signed dm ->
            let s' := (Zmod.signed x + Zmod.signed v + Zmod.signed r + d, Zmod.signed v + Zmod.signed r + d) in
            safe (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm) s' /\ in_track (Zmod.signed l) s' }.

  Lemma ctl_step_safe functions : spec_of_ctl_step functions -> spec_of_ctl_step_safe functions.
  Proof.
    intros Hstep st l um dm x v un u0 R k0 tr m (Hm & HD & HU & HL & Hroom & Hsafe).
    straightline_call.
    { repeat (match goal with |- _ /\ _ => split end); try eassumption; lia. }
    cbv [Basics.impl]; intros (-> & -> & HK & r & Hm' & Hr).
    split; [reflexivity|]. split; [reflexivity|]. split; [exact HK|].
    exists r. split; [exact Hm'|]. split.
    { rewrite Hr. apply filter_bound; lia. }
    intros d Hd. set (s' := (Zmod.signed x + Zmod.signed v + Zmod.signed r + d, Zmod.signed v + Zmod.signed r + d)).
    assert (Hs' : safe (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm) s').
    { pose proof (filter_safe (Zmod.signed l) (Zmod.signed um) (Zmod.signed dm) ltac:(lia) ltac:(lia) Hroom
                    (Zmod.signed x, Zmod.signed v) (Zmod.signed un) d Hsafe Hd) as Hf.
      rewrite <- Hr in Hf. unfold plant in Hf. unfold s'.
      replace (Zmod.signed x + Zmod.signed v + Zmod.signed r + d)
        with (Zmod.signed x + (Zmod.signed v + Zmod.signed r + d)) by lia.
      exact Hf. }
    split; [exact Hs'|]. apply (safe_in_track _ (Zmod.signed um) (Zmod.signed dm)); [lia|exact Hs'].
  Qed.

  (** Les cinq fonctions liées : les hypothèses sur les appelées sont toutes déchargées. *)
  Theorem ctl_linked functions :
    map.get functions "ctl_dist" = Some ctl_dist -> map.get functions "ctl_sat" = Some ctl_sat ->
    map.get functions "ctl_ok" = Some ctl_ok -> map.get functions "ctl_cmd" = Some ctl_cmd ->
    map.get functions "ctl_step" = Some ctl_step ->
    spec_of_ctl_step functions /\ spec_of_ctl_step_safe functions.
  Proof.
    intros Hdist Hsat Hok Hcmd Hstep.
    assert (S : spec_of_ctl_step functions).
    { repeat (first [assumption | eapply ctl_step_ok | eapply ctl_cmd_ok | eapply ctl_ok_ok
                    | eapply ctl_sat_ok | eapply ctl_dist_ok]). }
    split; [exact S|exact (ctl_step_safe _ S)].
  Qed.
End WithParameters.
