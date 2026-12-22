(** Filtre de sûreté d'un chariot sur la piste [0, L] : entiers, perturbation bornée.

    État [(x, v)] : position et vitesse.  Commande [u] (accélération), |u| <= U ; perturbation [d], |d| <= D < U.
    Plante, un pas : v' = v + u + d, x' = x + v'.
    Le filtre reçoit une commande nominale quelconque [un] : il l'applique (saturée) si tout état suivant possible reste dans l'invariant
    [safe], sinon il applique la commande de repli [backup]. *)
From Stdlib Require Import List ZArith Lia Bool Zwf Wellfounded.
Import ListNotations.
Local Open Scope Z_scope.

Section Chariot.
  Variables (L U D : Z).
  Hypothesis D_nonneg : 0 <= D.
  Hypothesis D_lt_U : D < U.

  (** Décélération garantie au freinage maximal, contre la pire perturbation. *)
  Definition brake : Z := U - D.

  (** Distance encore parcourue en freinant au maximum depuis la vitesse [v] (nulle si [v <= brake]) :
      somme de [v - k * brake] pour [k] de 1 à [v / brake]. *)
  Definition dist (v : Z) : Z := let n := Z.max 0 v / brake in n * v - brake * (n * (n + 1) / 2).

  Lemma brake_pos : 0 < brake. Proof. unfold brake; lia. Qed.

  Lemma dist_small v : v < brake -> dist v = 0.
  Proof.
    intros H. unfold dist. pose proof brake_pos.
    rewrite (Z.div_small (Z.max 0 v) brake) by lia. cbn. lia.
  Qed.

  (** Un pas de freinage : la distance se décompose en le pas suivant et le reste. *)
  Lemma dist_rec v : brake <= v -> dist v = (v - brake) + dist (v - brake).
  Proof.
    intros H. unfold dist. pose proof brake_pos.
    rewrite (Z.max_r 0 v), (Z.max_r 0 (v - brake)) by lia.
    replace (v / brake) with ((v - brake) / brake + 1).
    2:{ replace v with (v - brake + 1 * brake) at 2 by lia. rewrite Z.div_add by lia. reflexivity. }
    set (n := (v - brake) / brake).
    replace ((n + 1) * (n + 1 + 1) / 2) with (n * (n + 1) / 2 + (n + 1)).
    2:{ replace ((n + 1) * (n + 1 + 1)) with (n * (n + 1) + (n + 1) * 2) by lia. rewrite Z.div_add by lia. reflexivity. }
    ring.
  Qed.

  Lemma dist_ge0_mono v1 v2 : v1 <= v2 -> 0 <= dist v1 <= dist v2.
  Proof.
    pose proof brake_pos as Hb.
    revert v1. induction v2 as [v2 IH] using (well_founded_induction (Zwf_well_founded 0)). intros v1 H12.
    destruct (Z_lt_ge_dec v2 brake) as [H2|H2].
    - rewrite (dist_small v1), (dist_small v2) by lia. lia.
    - assert (Hrec : forall w, w <= v2 - brake -> 0 <= dist w <= dist (v2 - brake)).
      { intros w Hw. apply IH; [unfold Zwf; lia|exact Hw]. }
      pose proof (Hrec (v2 - brake) ltac:(lia)) as H0.
      rewrite (dist_rec v2) by lia.
      destruct (Z_lt_ge_dec v1 brake) as [H1|H1].
      + rewrite (dist_small v1) by lia. lia.
      + rewrite (dist_rec v1) by lia. pose proof (Hrec (v1 - brake) ltac:(lia)). lia.
  Qed.

  Lemma dist_nonneg v : 0 <= dist v.
  Proof. apply (dist_ge0_mono v v); lia. Qed.

  Lemma dist_mono v1 v2 : v1 <= v2 -> dist v1 <= dist v2.
  Proof. intros H. apply (dist_ge0_mono v1 v2 H). Qed.

  (** Invariant : on peut encore s'arrêter avant chacun des deux murs en freinant au maximum, quelle que soit la perturbation. *)
  Definition safe (s : Z * Z) : Prop := let (x, v) := s in dist (- v) <= x /\ x + dist v <= L.

  Definition in_track (s : Z * Z) : Prop := 0 <= fst s <= L.

  Lemma safe_in_track s : safe s -> in_track s.
  Proof.
    destruct s as [x v]. intros [H1 H2]. unfold in_track; cbn [fst].
    pose proof (dist_nonneg v). pose proof (dist_nonneg (- v)). lia.
  Qed.

  Definition safeb (s : Z * Z) : bool := let (x, v) := s in (dist (- v) <=? x) && (x + dist v <=? L).

  Lemma safeb_safe s : safeb s = true <-> safe s.
  Proof. destruct s as [x v]. unfold safeb, safe. rewrite andb_true_iff, !Z.leb_le. reflexivity. Qed.

  (** Plante. *)
  Definition plant (s : Z * Z) (u d : Z) : Z * Z := let (x, v) := s in let v' := v + u + d in (x + v', v').

  Definition sat (u : Z) : Z := Z.max (- U) (Z.min U u).

  Lemma sat_bound u : - U <= sat u <= U.
  Proof. unfold sat; lia. Qed.

  Lemma sat_opp u : sat (- u) = - sat u.
  Proof. unfold sat; lia. Qed.

  (** Garde : vérifie les deux perturbations extrêmes. *)
  Definition okb (s : Z * Z) (u : Z) : bool := safeb (plant s u (- D)) && safeb (plant s u D).

  (** Commande de repli : amener la vitesse vers [D] en direction du milieu de la piste. *)
  Definition target (x : Z) : Z := if L <? 2 * x then - D else D.
  Definition backup (s : Z * Z) : Z := let (x, v) := s in sat (target x - v).

  Definition filter (s : Z * Z) (un : Z) : Z := if okb s (sat un) then sat un else backup s.

  Lemma filter_bound s un : - U <= filter s un <= U.
  Proof. unfold filter. destruct (okb s (sat un)); [apply sat_bound|]. destruct s as [x v]. apply sat_bound. Qed.

  (** L'état suivant est monotone en la perturbation : les deux extrêmes suffisent. *)
  Lemma safe_between s u d : safe (plant s u (- D)) -> safe (plant s u D) -> - D <= d <= D -> safe (plant s u d).
  Proof.
    destruct s as [x v]. unfold plant, safe. intros [H1 _] [_ H4] Hd. split.
    - pose proof (dist_mono (- (v + u + d)) (- (v + u + - D)) ltac:(lia)). lia.
    - pose proof (dist_mono (v + u + d) (v + u + D) ltac:(lia)). lia.
  Qed.

  Lemma okb_exact s u : okb s u = true <-> (forall d, - D <= d <= D -> safe (plant s u d)).
  Proof.
    unfold okb. rewrite andb_true_iff, !safeb_safe. split.
    - intros [H1 H2] d Hd. apply safe_between; assumption.
    - intros H. split; apply H; lia.
  Qed.

  (** Marge nécessaire pour que le repli tienne : distance d'arrêt après un pas à la vitesse [2 * D]. *)
  Definition margin : Z := 2 * D + dist (2 * D).
  Hypothesis room : 2 * margin <= L.

  (** Moitié gauche : viser la vitesse [D] (vers la droite). *)
  Lemma backup_left x v d : 2 * x <= L -> safe (x, v) -> - D <= d <= D -> safe (plant (x, v) (sat (D - v)) d).
  Proof.
    intros Hx Hs Hd. pose proof brake_pos as Hb. pose proof (safe_in_track _ Hs) as Ht. unfold in_track in Ht; cbn [fst] in Ht.
    destruct Hs as [HsL HsR]. unfold plant, safe, sat, margin, brake in *.
    pose proof (dist_nonneg v) as Hn. pose proof (dist_nonneg (2 * D)) as Hn2.
    destruct (Z_lt_ge_dec U (D - v)) as [C1|C1].
    - (* il va vite vers la gauche : freinage maximal vers la droite *)
      rewrite Z.min_l, Z.max_r by lia.
      assert (Hw : U - D <= - v) by lia.
      rewrite (dist_rec (- v)) in HsL by (unfold brake; lia). unfold brake in HsL.
      split.
      + pose proof (dist_mono (- (v + U + d)) (- v - (U - D)) ltac:(lia)). lia.
      + pose proof (dist_mono (v + U + d) (2 * D) ltac:(lia)). lia.
    - destruct (Z_lt_ge_dec (D - v) (- U)) as [C2|C2].
      + (* il va vite vers la droite : freinage maximal vers la gauche *)
        rewrite Z.min_r, Z.max_l by lia.
        rewrite (dist_rec v) in HsR by (unfold brake; lia). unfold brake in HsR.
        split.
        * rewrite (dist_small (- (v + - U + d))) by (unfold brake; lia). lia.
        * pose proof (dist_mono (v + - U + d) (v - (U - D)) ltac:(lia)). lia.
      + (* la vitesse visée est atteignable *)
        rewrite Z.min_r, Z.max_r by lia.
        replace (v + (D - v) + d) with (D + d) by lia.
        split.
        * rewrite (dist_small (- (D + d))) by (unfold brake; lia). lia.
        * pose proof (dist_mono (D + d) (2 * D) ltac:(lia)). lia.
  Qed.

  (** Symétrie de la piste : [x -> L - x], [v -> - v]. *)
  Definition mirror (s : Z * Z) : Z * Z := let (x, v) := s in (L - x, - v).

  Lemma mirror_mirror s : mirror (mirror s) = s.
  Proof. destruct s as [x v]. cbn. f_equal; lia. Qed.

  Lemma safe_mirror s : safe (mirror s) <-> safe s.
  Proof. destruct s as [x v]. unfold mirror, safe. rewrite Z.opp_involutive. lia. Qed.

  Lemma plant_mirror s u d : plant (mirror s) (- u) (- d) = mirror (plant s u d).
  Proof. destruct s as [x v]. unfold mirror, plant. f_equal; lia. Qed.

  (** Le repli conserve l'invariant contre toute perturbation admissible. *)
  Theorem backup_safe s d : safe s -> - D <= d <= D -> safe (plant s (backup s) d).
  Proof.
    destruct s as [x v]. intros Hs Hd. unfold backup, target. destruct (Z.ltb_spec L (2 * x)) as [Hx|Hx].
    - apply safe_mirror. rewrite <- plant_mirror, <- sat_opp. cbn [mirror].
      replace (- (- D - v)) with (D - - v) by lia.
      apply backup_left; [lia| |lia]. exact (proj2 (safe_mirror (x, v)) Hs).
    - apply backup_left; assumption || lia.
  Qed.

  (** Sûreté du filtre : quelle que soit la commande nominale, l'invariant est conservé. *)
  Theorem filter_safe s un d : safe s -> - D <= d <= D -> safe (plant s (filter s un) d).
  Proof.
    intros Hs Hd. unfold filter. destruct (okb s (sat un)) eqn:E.
    - exact (proj1 (okb_exact _ _) E d Hd).
    - apply backup_safe; assumption.
  Qed.

  (** Le filtre n'intervient que si une perturbation admissible ferait sortir de l'invariant. *)
  Theorem filter_minimal s un : filter s un <> sat un -> exists d, - D <= d <= D /\ ~ safe (plant s (sat un) d).
  Proof.
    unfold filter. destruct (okb s (sat un)) eqn:E; [congruence|]. intros _.
    unfold okb in E. apply andb_false_iff in E. destruct E as [E|E]; [exists (- D)|exists D]; (split; [lia|]);
      intros H; apply safeb_safe in H; congruence.
  Qed.

  (** Exécution en boucle fermée : une liste (commande nominale, perturbation) par pas ; toute politique nominale,
      même adaptative, produit une telle liste. *)
  Fixpoint run (s : Z * Z) (l : list (Z * Z)) : list (Z * Z) :=
    s :: match l with [] => [] | (un, d) :: r => run (plant s (filter s un) d) r end.

  Theorem run_safe l : forall s, safe s -> Forall (fun p => - D <= snd p <= D) l -> Forall safe (run s l).
  Proof.
    induction l as [|[un d] r IH]; intros s Hs Hl; constructor; auto.
    inversion_clear Hl. apply IH; [apply filter_safe|]; assumption.
  Qed.

  (** État initial : tout état au repos sur la piste vérifie l'invariant. *)
  Lemma safe_rest x : 0 <= x <= L -> safe (x, 0).
  Proof. intros H. unfold safe. rewrite !(dist_small) by (pose proof brake_pos; cbn; lia). lia. Qed.

  Corollary run_in_track x0 l : 0 <= x0 <= L -> Forall (fun p => - D <= snd p <= D) l -> Forall in_track (run (x0, 0) l).
  Proof.
    intros H0 Hl. eapply Forall_impl; [exact safe_in_track|]. apply run_safe; [apply safe_rest; exact H0|exact Hl].
  Qed.

  (** Maximalité : hors de l'invariant, aucune loi de commande bornée ne garde le chariot sur la piste. *)
  Fixpoint traj (pol : Z * Z -> Z) (s : Z * Z) (ds : list Z) : list (Z * Z) :=
    s :: match ds with [] => [] | d :: r => traj pol (plant s (pol s) d) r end.

  Definition bounded_policy (pol : Z * Z -> Z) : Prop := forall s, - U <= pol s <= U.

  (** Perturbation constante vers la droite : tant qu'on est sur la piste et trop rapide, on le reste et on avance. *)
  Lemma escape_right pol : bounded_policy pol ->
    forall n s, L < fst s + dist (snd s) -> L - fst s < Z.of_nat n -> ~ Forall in_track (traj pol s (repeat D n)).
  Proof.
    intros Hp. pose proof brake_pos as Hb. induction n as [|n IH]; intros s Hbad Hfuel Hall.
    - inversion Hall as [|? ? Ht _]; subst. unfold in_track in Ht. lia.
    - cbn [repeat traj] in Hall. inversion Hall as [|? ? Ht Hrest]; subst.
      destruct s as [x v]. cbn [fst snd] in *. unfold in_track in Ht. cbn [fst] in Ht.
      assert (Hv : brake < v).
      { destruct (Z_lt_ge_dec brake v); [assumption|]. exfalso.
        assert (dist v = 0); [|lia].
        destruct (Z.eq_dec v brake) as [->|]; [|apply dist_small; lia].
        rewrite dist_rec by lia. rewrite Z.sub_diag. rewrite (dist_small 0) by lia. lia. }
      pose proof (Hp (x, v)) as Hu.
      eapply IH; [| |exact Hrest]; unfold plant; cbn [fst snd]; rewrite ?Nat2Z.inj_succ in *.
      + rewrite (dist_rec v) in Hbad by lia. unfold brake in *.
        pose proof (dist_mono (v - (U - D)) (v + pol (x, v) + D) ltac:(lia)). lia.
      + unfold brake in *. lia.
  Qed.

  Lemma traj_mirror pol ds : forall s,
    traj pol s (map Z.opp ds) = map mirror (traj (fun s' => - pol (mirror s')) (mirror s) ds).
  Proof.
    induction ds as [|d r IH]; intros s.
    - cbn [map traj]. now rewrite mirror_mirror.
    - cbn [map traj]. rewrite mirror_mirror. f_equal. rewrite IH. f_equal. f_equal.
      cbv beta. rewrite ?mirror_mirror. rewrite <- plant_mirror, Z.opp_involutive. reflexivity.
  Qed.

  Lemma escape_left pol : bounded_policy pol ->
    forall n s, fst s < dist (- snd s) -> fst s < Z.of_nat n -> ~ Forall in_track (traj pol s (repeat (- D) n)).
  Proof.
    intros Hp n s Hbad Hfuel Hall.
    assert (E : repeat (- D) n = map Z.opp (repeat D n)) by (rewrite map_repeat; reflexivity).
    rewrite E, traj_mirror in Hall. rewrite Forall_map in Hall.
    assert (Hin : forall s', in_track (mirror s') <-> in_track s').
    { intros [x v]. unfold in_track; cbn. lia. }
    eapply (escape_right (fun s' => - pol (mirror s'))) with (n := n) (s := mirror s).
    - intros s'. specialize (Hp (mirror s')). lia.
    - destruct s as [x v]. cbn in *. lia.
    - destruct s as [x v]. cbn in *. lia.
    - eapply Forall_impl; [|exact Hall]. intros s'. apply Hin.
  Qed.

  Definition viable (s : Z * Z) : Prop :=
    exists pol, bounded_policy pol /\ forall ds, Forall (fun d => - D <= d <= D) ds -> Forall in_track (traj pol s ds).

  (** [safe] est exactement l'ensemble des états d'où une loi de commande bornée garde le chariot sur la piste :
      l'invariant n'est pas seulement suffisant, il est le plus grand possible. *)
  Theorem safe_iff_viable s : safe s <-> viable s.
  Proof.
    split.
    - intros Hs. exists backup. split.
      + intros [x v]. apply sat_bound.
      + intros ds. revert s Hs. induction ds as [|d r IH]; intros s Hs Hd; constructor; auto using safe_in_track.
        inversion_clear Hd. apply IH; [apply backup_safe|]; assumption.
    - intros (pol & Hp & Hv). destruct (safeb s) eqn:E; [apply safeb_safe; exact E|]. exfalso.
      destruct s as [x v]. unfold safeb in E. apply andb_false_iff in E.
      assert (Hrep : forall n a, - D <= a <= D -> Forall (fun d => - D <= d <= D) (repeat a n)).
      { intros n a Ha. apply Forall_forall. intros y Hy. apply repeat_spec in Hy. subst. exact Ha. }
      destruct E as [E|E]; apply Z.leb_gt in E.
      + apply (escape_left pol Hp (S (Z.to_nat x)) (x, v)); [exact E|cbn [fst]; lia|apply Hv, Hrep; lia].
      + apply (escape_right pol Hp (S (Z.to_nat (L - x))) (x, v)); [exact E|cbn [fst]; lia|apply Hv, Hrep; lia].
  Qed.
End Chariot.
