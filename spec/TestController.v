(** Scénarios calculés (L = 100, U = 5, D = 2), contre-exemples pour des gardes affaiblies, et axiomes. *)
From Stdlib Require Import List ZArith Lia Bool.
Import ListNotations.
From AizelinController Require Import Controller.
Local Open Scope Z_scope.

Definition L : Z := 100.  Definition U : Z := 5.  Definition D : Z := 2.

(** Les hypothèses sur les paramètres sont satisfiables. *)
Example params_ok : 0 <= D /\ D < U /\ 2 * margin U D <= L.
Proof. vm_compute. intuition discriminate. Qed.

Definition in_trackb (s : Z * Z) : bool := (0 <=? fst s) && (fst s <=? L).

(** Commande nominale agressive vers chaque mur, perturbation extrême. *)
Definition scen : list (Z * Z) := repeat (100, 2) 8 ++ repeat (100, -2) 3 ++ repeat (-100, -2) 9 ++ repeat (100, 2) 4.
Definition states := run L U D (50, 0) scen.

Example run_trace : states =
  [(50,0); (57,7); (71,14); (82,11); (90,8); (95,5); (97,2); (97,0); (97,0); (93,-4); (92,-1); (88,-4); (77,-11); (59,-18);
   (44,-15); (32,-12); (23,-9); (17,-6); (14,-3); (14,0); (7,-7); (7,0); (14,7); (28,14); (39,11)].
Proof. vm_compute. reflexivity. Qed.

Example run_stays : forallb in_trackb states = true.
Proof. vm_compute. reflexivity. Qed.

(** Le filtre laisse passer la commande nominale à certains pas et la remplace à d'autres : ni transparent ni bloquant. *)
Definition accepted : list bool := map (fun p => okb L U D (fst p) (sat U (fst (snd p)))) (combine states scen).
Example run_mixed : (length (List.filter (fun b => b) accepted), length (List.filter negb accepted)) = (9, 15)%nat.
Proof. vm_compute. reflexivity. Qed.

(** Garde affaiblie 1 : vérifier seulement que la position suivante est sur la piste, sans distance d'arrêt. *)
Definition weak_pos (s : Z * Z) (un : Z) : Z :=
  if in_trackb (plant s (sat U un) (- D)) && in_trackb (plant s (sat U un) D) then sat U un else backup L U D s.

(** Garde affaiblie 2 : ignorer la perturbation. *)
Definition weak_nodist (s : Z * Z) (un : Z) : Z := if safeb L U D (plant s (sat U un) 0) then sat U un else backup L U D s.

Fixpoint run_with (f : Z * Z -> Z -> Z) (s : Z * Z) (l : list (Z * Z)) : list (Z * Z) :=
  s :: match l with [] => [] | (un, d) :: r => run_with f (plant s (f s un) d) r end.

Lemma run_with_filter l : forall s, run_with (filter L U D) s l = run L U D s l.
Proof. induction l as [|[un d] r IH]; intros s; cbn [run_with run]; [reflexivity|]. now rewrite IH. Qed.

Example weak_pos_crashes : existsb (fun s => negb (in_trackb s)) (run_with weak_pos (50, 0) scen) = true.
Proof. vm_compute. reflexivity. Qed.

(** Avec la perturbation ignorée, une commande nominale qui freine légèrement suffit à sortir de la piste. *)
Example weak_nodist_crashes : existsb (fun s => negb (in_trackb s)) (run_with weak_nodist (50, 0) (repeat (-1, 2) 30)) = true.
Proof. vm_compute. reflexivity. Qed.

Example filter_holds_there : forallb in_trackb (run L U D (50, 0) (repeat (-1, 2) 30)) = true.
Proof. vm_compute. reflexivity. Qed.

(** Maximalité : (95, 10) est sur la piste mais hors de l'invariant ; même le freinage maximal en sort. *)
Example doomed : safeb L U D (95, 10) = false /\ in_trackb (95, 10) = true
  /\ existsb (fun s => negb (in_trackb s)) (traj (fun _ => - U) (95, 10) (repeat D 4)) = true.
Proof. vm_compute. auto. Qed.

(** Instanciation du théorème de boucle fermée. *)
Example closed_loop : forall l, Forall (fun p => - D <= snd p <= D) l -> Forall (in_track L) (run L U D (50, 0) l).
Proof.
  intros l Hl. destruct params_ok as (H1 & H2 & H3).
  apply (run_in_track L U D H1 H2 H3 50 l); [unfold L; lia|exact Hl].
Qed.

Print Assumptions Controller.run_in_track.
Print Assumptions Controller.filter_minimal.
Print Assumptions Controller.safe_iff_viable.
Print Assumptions closed_loop.
