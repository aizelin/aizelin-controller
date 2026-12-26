(** Capteur imparfait (L = 100, U = 5, D = 2, erreurs d'au plus 1) : hypothèses satisfiables, exécutions calculées, sorties de piste du
    filtre de [Controller.v] avec les mêmes erreurs ou avec un pas de retard, et axiomes. *)
From Stdlib Require Import List ZArith Lia Bool.
Import ListNotations.
From AizelinController Require Import Controller NoisyController.
Local Open Scope Z_scope.

Definition L : Z := 100.  Definition U : Z := 5.  Definition D : Z := 2.
Definition stays (l : list (Z * Z)) : bool := forallb (fun s => (0 <=? fst s) && (fst s <=? L)) l.

Definition admissibleb (e f : Z) (p : (Z * Z) * (Z * Z)) : bool :=
  (Z.abs (snd (fst p)) <=? D) && (Z.abs (fst (snd p)) <=? e) && (Z.abs (snd (snd p)) <=? f).

Lemma admissibleb_ok e f l : forallb (admissibleb e f) l = true -> Forall (admissible D e f) l.
Proof.
  intros H. apply Forall_forall. intros p Hp. rewrite forallb_forall in H. specialize (H p Hp).
  unfold admissibleb in H. rewrite !andb_true_iff, !Z.leb_le in H. unfold admissible. lia.
Qed.

(** Les hypothèses sur les paramètres sont satisfiables, avec bruit, et avec bruit et retard. *)
Example noisy_params_ok : 0 <= D /\ D < U /\ 2 * nmargin U D 1 + 2 * 1 <= L.
Proof. vm_compute. intuition discriminate. Qed.
Example delayed_params_ok : 2 * nmargin U D (1 + D) + 2 * (1 + 1 + D) <= L.
Proof. vm_compute. discriminate. Qed.

(** Erreur de position seule : (commande nominale, perturbation), (erreur de position, erreur de vitesse). *)
Definition noise_pos : list ((Z * Z) * (Z * Z)) :=
  [((-5,-2),(-1,0)); ((-5,-2),(-1,0)); ((-5,0),(-1,0)); ((-5,-2),(-1,0)); ((0,-2),(1,0)); ((-5,-2),(-1,0)); ((-5,-2),(-1,0))].
(** Erreur de vitesse seule. *)
Definition noise_vel : list ((Z * Z) * (Z * Z)) :=
  [((-5,-2),(0,-1)); ((-5,-2),(0,0)); ((-5,-2),(0,-1)); ((-5,0),(0,-1)); ((0,-2),(0,1)); ((-5,-2),(0,-1))].

Example noise_admissible : forallb (admissibleb 1 0) noise_pos && forallb (admissibleb 0 1) noise_vel = true.
Proof. vm_compute. reflexivity. Qed.

(** Cas fautif : le filtre de [Controller.v] sort de la piste, avec l'une ou l'autre erreur. *)
Example filter_pos_noise_trace :
  nrun (filter L U D) (50, 0) noise_pos = [(50,0); (43,-7); (29,-14); (20,-9); (14,-6); (6,-8); (1,-5); (-1,-2)].
Proof. vm_compute. reflexivity. Qed.
Example filter_vel_noise_trace :
  nrun (filter L U D) (50, 0) noise_vel = [(50,0); (43,-7); (29,-14); (18,-11); (12,-6); (4,-8); (-1,-5)].
Proof. vm_compute. reflexivity. Qed.

(** Le filtre renforcé reste sur la piste avec les mêmes erreurs et perturbations. *)
Example nfilter_holds_there :
  stays (nrun (nfilter L U D 1 1) (50, 0) noise_pos) && stays (nrun (nfilter L U D 1 1) (50, 0) noise_vel) = true.
Proof. vm_compute. reflexivity. Qed.

(** Il laisse passer certaines commandes nominales et en remplace d'autres. *)
Example nfilter_mixed : nfilter L U D 1 1 (50, 0) (-5) = -5 /\ nfilter L U D 1 1 (29, -14) (-5) = 5.
Proof. vm_compute. auto. Qed.

(** Capteur exact mais en retard d'un pas : le filtre de [Controller.v] sort de la piste, avec la mesure ancienne telle quelle comme
    avec la prédiction. *)
Definition late_raw : list ((Z * Z) * (Z * Z)) := repeat ((-5,-2),(0,0)) 4.
Definition late_pred : list ((Z * Z) * (Z * Z)) := ((-5,-2),(0,0)) :: ((1,-2),(0,0)) :: repeat ((-5,-2),(0,0)) 3.

Example filter_late_raw : stays (drun (fun m _ => m) (filter L U D) (50, 0) (50, 0) late_raw) = false.
Proof. vm_compute. reflexivity. Qed.
Example filter_late_pred : stays (drun predict (filter L U D) (50, 0) (50, 0) late_pred) = false.
Proof. vm_compute. reflexivity. Qed.
Example dfilter_holds_there : stays (drun predict (dfilter L U D 1 1) (50, 0) (50, 0) late_pred) = true.
Proof. vm_compute. reflexivity. Qed.

(** Instanciations des théorèmes de boucle fermée, erreurs non nulles. *)
Example noisy_closed_loop : forall l, Forall (admissible D 1 1) l -> Forall (in_track L) (nrun (nfilter L U D 1 1) (50, 0) l).
Proof.
  intros l Hl. destruct noisy_params_ok as (H1 & H2 & H3).
  apply nrun_in_track; try assumption; try lia. apply (proj1 (safeb_safe _ _ _ _)). vm_compute. reflexivity.
Qed.

Example delayed_closed_loop : forall l, Forall (admissible D 1 1) l ->
  Forall (in_track L) (drun predict (dfilter L U D 1 1) (50, 0) (50, 0) l).
Proof.
  intros l Hl. destruct noisy_params_ok as (H1 & H2 & _). pose proof delayed_params_ok as H3.
  apply drun_in_track; try assumption; try lia.
  - apply (proj1 (safeb_safe _ _ _ _)). vm_compute. reflexivity.
  - unfold near, D; cbn [fst snd]. lia.
Qed.

Print Assumptions nbackup_safe.
Print Assumptions nfilter_safe.
Print Assumptions nfilter_minimal.
Print Assumptions nrun_in_track.
Print Assumptions safe_iff_nviable.
Print Assumptions nfilter_exact_sensor.
Print Assumptions drun_in_track.
Print Assumptions noisy_closed_loop.
Print Assumptions delayed_closed_loop.
