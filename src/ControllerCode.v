(** Filtre de sûreté en bedrock2 (RV32IM) ; modèle : [dist], [okb], [backup], [filter] de spec/Controller.v.
    Toutes les valeurs sont des mots signés de 32 bits.  [ctl_step] lit [x], [v] et la commande nominale dans 3 mots en mémoire
    et écrit la commande appliquée dans le quatrième. *)
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** Distance d'arrêt depuis la vitesse [w], avec la décélération garantie [b] : [n*w - b*n*(n+1)/2], [n = w / b]. *)
Definition ctl_dist := func! (w, b) ~> s {
  s = $0;
  if ($0 .< w) {
    n = coq:(expr.op bopname.divu (expr.var "w") (expr.var "b"));
    s = n * w - b * ((n * (n + $1)) >> $1)
  }
}.

(** Saturation de la commande dans [[-u, u]]. *)
Definition ctl_sat := func! (c, u) ~> r {
  r = c;
  if (u .< r) { r = u };
  if (r .< $0 - u) { r = $0 - u }
}.

(** Garde : [ok = 1] si les deux perturbations extrêmes laissent l'état dans l'invariant. *)
Definition ctl_ok := func! (x, v, r, l, um, dm) ~> ok {
  b = um - dm;
  w = v + r + dm;
  unpack! s = ctl_dist(w, b);
  ok = $1;
  if (l .< x + w + s) { ok = $0 };
  w = v + r - dm;
  unpack! s = ctl_dist($0 - w, b);
  if (x + w .< s) { ok = $0 }
}.

(** Commande appliquée : la nominale saturée si la garde passe, sinon le repli (viser [dm] vers le milieu de la piste). *)
Definition ctl_cmd := func! (x, v, un, l, um, dm) ~> r {
  unpack! r = ctl_sat(un, um);
  unpack! ok = ctl_ok(x, v, r, l, um, dm);
  if (ok == $0) {
    t = dm;
    if (l .< x + x) { t = $0 - dm };
    unpack! r = ctl_sat(t - v, um)
  }
}.

(** Un pas : [st] = [[x; v; nominale; commande]]. *)
Definition ctl_step := func! (st, l, um, dm) {
  x = load4(st);
  v = load4(st + $4);
  un = load4(st + $8);
  unpack! r = ctl_cmd(x, v, un, l, um, dm);
  store4(st + $12, r)
}.
