(** Filtre de sûreté avec un capteur imparfait : erreur bornée sur la position (|ex| <= e) et la vitesse (|ev| <= f), puis retard d'un pas.

    Le filtre ne voit que la mesure ; l'invariant [safe] de [Controller.v], inchangé, porte sur l'état vrai.  La garde accepte la commande
    nominale si tout état compatible avec la mesure reste dans [safe] ; le repli vise la vitesse [D + f] au lieu de [D].
    Portée : la spécification seulement, ni le code bedrock2 ni le binaire, qui réalisent [Controller.filter]. *)
From Stdlib Require Import List ZArith Lia Bool.
Import ListNotations.
From AizelinController Require Import Controller.
Local Open Scope Z_scope.

(** Boucle fermée avec bruit : par pas, (commande nominale, perturbation) et (erreur de position, erreur de vitesse).
    [ctl] reçoit la mesure ; la plante avance l'état vrai. *)
Fixpoint nrun (ctl : Z * Z -> Z -> Z) (s : Z * Z) (l : list ((Z * Z) * (Z * Z))) : list (Z * Z) :=
  s :: match l with
       | [] => []
       | ((un, d), (ex, ev)) :: r => nrun ctl (plant s (ctl (fst s + ex, snd s + ev) un) d) r
       end.

(** Boucle fermée avec retard d'un pas : [ctl] reçoit l'estimation [est], calculée par [pred] à partir de la mesure (bruitée) de l'état
    précédent et de la commande précédente. *)
Fixpoint drun (pred : Z * Z -> Z -> Z * Z) (ctl : Z * Z -> Z -> Z) (s est : Z * Z) (l : list ((Z * Z) * (Z * Z))) : list (Z * Z) :=
  s :: match l with
       | [] => []
       | ((un, d), (ex, ev)) :: r =>
           drun pred ctl (plant s (ctl est un) d) (pred (fst s + ex, snd s + ev) (ctl est un)) r
       end.

Definition predict (m : Z * Z) (u : Z) : Z * Z := plant m u 0.

Definition admissible (D e f : Z) (p : (Z * Z) * (Z * Z)) : Prop :=
  - D <= snd (fst p) <= D /\ - e <= fst (snd p) <= e /\ - f <= snd (snd p) <= f.

(** La mesure [m] est compatible avec l'état vrai [s]. *)
Definition near (e f : Z) (s m : Z * Z) : Prop := - e <= fst m - fst s <= e /\ - f <= snd m - snd s <= f.

Section Noisy.
  Variables (L U D e f : Z).
  Hypothesis D_nonneg : 0 <= D.
  Hypothesis D_lt_U : D < U.
  Hypothesis e_nonneg : 0 <= e.
  Hypothesis f_nonneg : 0 <= f.

  (** Garde : les deux coins extrêmes des états compatibles avec la mesure, chacun avec la perturbation qui l'aggrave. *)
  Definition nokb (m : Z * Z) (u : Z) : bool :=
    let (x, v) := m in safeb L U D (plant (x - e, v - f) u (- D)) && safeb L U D (plant (x + e, v + f) u D).

  Definition ntarget (x : Z) : Z := if L <? 2 * x then - (D + f) else D + f.
  Definition nbackup (m : Z * Z) : Z := let (x, v) := m in sat U (ntarget x - v).
  Definition nfilter (m : Z * Z) (un : Z) : Z := if nokb m (sat U un) then sat U un else nbackup m.

  Lemma nfilter_bound m un : - U <= nfilter m un <= U.
  Proof. unfold nfilter, nbackup, sat. destruct (nokb m _); [|destruct m]; lia. Qed.

  Let mono v1 v2 : v1 <= v2 -> dist U D v1 <= dist U D v2.
  Proof. intros H. eapply dist_mono; eassumption. Qed.
  Let nonneg v : 0 <= dist U D v.
  Proof. eapply dist_nonneg; eassumption. Qed.
  Let small v : v < U - D -> dist U D v = 0.
  Proof. intros H. eapply dist_small; eassumption. Qed.
  Let rec_ v : U - D <= v -> dist U D v = v - (U - D) + dist U D (v - (U - D)).
  Proof. intros H. eapply dist_rec; eassumption. Qed.

  (** La garde est exacte : elle accepte [u] si et seulement si tout état compatible avec la mesure reste dans [safe]. *)
  Lemma nokb_exact m u :
    nokb m u = true <-> (forall s d, near e f s m -> - D <= d <= D -> safe L U D (plant s u d)).
  Proof.
    destruct m as [xm vm]. unfold nokb. rewrite andb_true_iff, !safeb_safe. split.
    - intros [H1 H2] [x v] d [Hx Hv] Hd. cbn [fst snd] in *. unfold plant, safe in *.
      destruct H1 as [H1 _], H2 as [_ H2]. split.
      + pose proof (mono (- (v + u + d)) (- (vm - f + u + - D)) ltac:(lia)). lia.
      + pose proof (mono (v + u + d) (vm + f + u + D) ltac:(lia)). lia.
    - intros H. split; apply H; unfold near; cbn [fst snd]; lia.
  Qed.

  (** Distance parcourue, arrêt compris, après un pas à la plus grande vitesse que le repli peut laisser. *)
  Definition nmargin : Z := 2 * (D + f) + dist U D (2 * (D + f)).
  Hypothesis nroom : 2 * nmargin + 2 * e <= L.

  Lemma nbackup_right x v vm d :
    x + nmargin <= L -> - f <= vm - v <= f -> safe L U D (x, v) -> - D <= d <= D ->
    safe L U D (plant (x, v) (sat U (D + f - vm)) d).
  Proof.
    intros Hx Hv [HL HR] Hd. unfold plant, safe, sat, nmargin in *.
    pose proof (nonneg v) as N1. pose proof (nonneg (- v)) as N2.
    destruct (Z_lt_ge_dec U (D + f - vm)) as [C1|C1].
    - (* la mesure indique une vitesse forte vers la gauche : freinage maximal vers la droite *)
      rewrite Z.min_l, Z.max_r by lia. split.
      + destruct (Z_lt_ge_dec (- v) (U - D)) as [C|C].
        * rewrite (small (- (v + U + d))) by lia. lia.
        * rewrite (rec_ (- v)) in HL by lia.
          pose proof (mono (- (v + U + d)) (- v - (U - D)) ltac:(lia)). lia.
      + pose proof (mono (v + U + d) (2 * (D + f)) ltac:(lia)). lia.
    - destruct (Z_lt_ge_dec (D + f - vm) (- U)) as [C2|C2].
      + (* vitesse forte vers la droite : freinage maximal vers la gauche *)
        rewrite Z.min_r, Z.max_l by lia. rewrite (rec_ v) in HR by lia. split.
        * rewrite (small (- (v + - U + d))) by lia. lia.
        * pose proof (mono (v + - U + d) (v - (U - D)) ltac:(lia)). lia.
      + (* vitesse visée atteignable, à l'erreur de mesure près : la vitesse vraie obtenue est dans [0, 2 (D + f)] *)
        rewrite Z.min_r, Z.max_r by lia. split.
        * rewrite (small (- (v + (D + f - vm) + d))) by lia. lia.
        * pose proof (mono (v + (D + f - vm) + d) (2 * (D + f)) ltac:(lia)). lia.
  Qed.

  Theorem nbackup_safe s m d : safe L U D s -> near e f s m -> - D <= d <= D -> safe L U D (plant s (nbackup m) d).
  Proof.
    destruct s as [x v], m as [xm vm]. intros Hs [Hx Hv] Hd. cbn [fst snd] in *.
    unfold nbackup, ntarget. destruct (Z.ltb_spec L (2 * xm)) as [C|C].
    - assert (Hs' : safe L U D (L - x, - v)).
      { unfold safe in *. rewrite Z.opp_involutive. lia. }
      pose proof (nbackup_right (L - x) (- v) (- vm) (- d) ltac:(lia) ltac:(lia) Hs' ltac:(lia)) as H.
      assert (E : sat U (D + f - - vm) = - sat U (- (D + f) - vm)) by (unfold sat; lia).
      rewrite E in H. set (u := sat U (- (D + f) - vm)) in *. unfold plant, safe in *.
      replace (- v + - u + - d) with (- (v + u + d)) in H by lia. rewrite Z.opp_involutive in H. lia.
    - apply nbackup_right; [lia|exact Hv|exact Hs|exact Hd].
  Qed.

  (** Sûreté : l'état vrai reste dans l'invariant pour toute commande nominale, toute erreur et toute perturbation admises. *)
  Theorem nfilter_safe s m un d : safe L U D s -> near e f s m -> - D <= d <= D -> safe L U D (plant s (nfilter m un) d).
  Proof.
    intros Hs Hm Hd. unfold nfilter. destruct (nokb m (sat U un)) eqn:E.
    - exact (proj1 (nokb_exact _ _) E s d Hm Hd).
    - apply nbackup_safe; assumption.
  Qed.

  (** Le filtre n'intervient que si un état compatible avec la mesure et une perturbation admissible font sortir de [safe]. *)
  Theorem nfilter_minimal m un :
    nfilter m un <> sat U un -> exists s d, near e f s m /\ - D <= d <= D /\ ~ safe L U D (plant s (sat U un) d).
  Proof.
    unfold nfilter. destruct (nokb m (sat U un)) eqn:E; [congruence|]. intros _. destruct m as [xm vm].
    unfold nokb in E. apply andb_false_iff in E.
    destruct E as [E|E]; [exists (xm - e, vm - f), (- D)|exists (xm + e, vm + f), D];
      (split; [unfold near; cbn [fst snd]; lia|split; [lia|]]); intros H; apply safeb_safe in H; congruence.
  Qed.

  Theorem nrun_safe l : forall s, safe L U D s -> Forall (admissible D e f) l -> Forall (safe L U D) (nrun nfilter s l).
  Proof.
    induction l as [|[[un d] [ex ev]] r IH]; intros s Hs Hl; constructor; auto.
    inversion_clear Hl as [|? ? Hp Hr]. destruct Hp as (Hd & Hx & Hv). cbn [fst snd] in *.
    apply IH; [|exact Hr]. apply nfilter_safe; [exact Hs| |exact Hd]. unfold near; cbn [fst snd]; lia.
  Qed.

  Let in_track_of_safe s : safe L U D s -> in_track L s.
  Proof. intros H. eapply safe_in_track; eassumption. Qed.

  Corollary nrun_in_track s l :
    safe L U D s -> Forall (admissible D e f) l -> Forall (in_track L) (nrun nfilter s l).
  Proof. intros Hs Hl. eapply Forall_impl; [exact in_track_of_safe|]. apply nrun_safe; assumption. Qed.

  (** États d'où une loi de commande bornée, fonction de la seule mesure courante, garde le chariot sur la piste. *)
  Definition nviable (s : Z * Z) : Prop :=
    exists pol, bounded_policy U pol /\
      forall l, Forall (admissible D e f) l -> Forall (in_track L) (nrun (fun m _ => pol m) s l).

  Lemma nrun_exact pol ds : forall s,
    nrun (fun m _ => pol m) s (map (fun d => ((0, d), (0, 0))) ds) = traj pol s ds.
  Proof.
    induction ds as [|d r IH]; intros [x v]; cbn [map nrun traj]; [reflexivity|].
    cbn [fst snd]. rewrite !Z.add_0_r, IH. reflexivity.
  Qed.

  (** Le bruit ne réduit pas l'ensemble des états sûrs : sous [nroom], [safe] est aussi l'ensemble des états tenables avec bruit. *)
  Theorem safe_iff_nviable s : safe L U D s <-> nviable s.
  Proof.
    split.
    - intros Hs. exists nbackup. split; [intros [x v]; unfold nbackup, sat; lia|].
      intros l. revert s Hs. induction l as [|[[un d] [ex ev]] r IH]; intros s Hs Hl; constructor; auto.
      inversion_clear Hl as [|? ? Hp Hr]. destruct Hp as (Hd & Hx & Hv). cbn [fst snd] in *.
      apply IH; [|exact Hr]. apply nbackup_safe; [exact Hs| |exact Hd]. unfold near; cbn [fst snd]; lia.
    - intros (pol & Hp & Hv).
      assert (R : 2 * margin U D <= L).
      { unfold margin, nmargin in *. pose proof (mono (2 * D) (2 * (D + f)) ltac:(lia)). lia. }
      eapply safe_iff_viable; try eassumption. exists pol. split; [exact Hp|]. intros ds Hds.
      rewrite <- nrun_exact. apply Hv. rewrite Forall_map. eapply Forall_impl; [|exact Hds].
      intros d Hd. cbv beta in Hd. unfold admissible; cbn [fst snd]. lia.
  Qed.
End Noisy.

(** Sans erreur de mesure, on retrouve le filtre de [Controller.v]. *)
Lemma nfilter_exact_sensor L U D m un : nfilter L U D 0 0 m un = filter L U D m un.
Proof.
  destruct m as [x v]. unfold nfilter, filter, nokb, okb, nbackup, backup, ntarget, target.
  rewrite !Z.sub_0_r, !Z.add_0_r. reflexivity.
Qed.

(** Retard d'un pas : l'estimation [predict] a une erreur bornée, donc le retard est un cas particulier du bruit. *)
Section Delayed.
  Variables (L U D e f : Z).
  Hypothesis D_nonneg : 0 <= D.
  Hypothesis D_lt_U : D < U.
  Hypothesis e_nonneg : 0 <= e.
  Hypothesis f_nonneg : 0 <= f.

  Definition dfilter : Z * Z -> Z -> Z := nfilter L U D (e + f + D) (f + D).
  Hypothesis droom : 2 * nmargin U D (f + D) + 2 * (e + f + D) <= L.

  Lemma predict_near s m u d : near e f s m -> - D <= d <= D -> near (e + f + D) (f + D) (plant s u d) (predict m u).
  Proof. destruct s as [x v], m as [xm vm]. unfold near, predict, plant. cbn [fst snd]. intros H Hd. lia. Qed.

  Theorem drun_safe l : forall s est, safe L U D s -> near (e + f + D) (f + D) s est ->
    Forall (admissible D e f) l -> Forall (safe L U D) (drun predict dfilter s est l).
  Proof.
    induction l as [|[[un d] [ex ev]] r IH]; intros s est Hs He Hl; constructor; auto.
    inversion_clear Hl as [|? ? Hp Hr]. destruct Hp as (Hd & Hx & Hv). cbn [fst snd] in *.
    apply IH; [| |exact Hr].
    - apply nfilter_safe; lia || assumption.
    - apply predict_near; [unfold near; cbn [fst snd]; lia|exact Hd].
  Qed.

  Corollary drun_in_track s est l : safe L U D s -> near (e + f + D) (f + D) s est ->
    Forall (admissible D e f) l -> Forall (in_track L) (drun predict dfilter s est l).
  Proof.
    intros Hs He Hl. eapply Forall_impl; [|apply drun_safe; eassumption].
    intros a Ha. eapply safe_in_track; eassumption.
  Qed.
End Delayed.
