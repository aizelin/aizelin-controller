(** Sortie C du code bedrock2 (back-end ToCString). *)
Require Import bedrock2.ToCString bedrock2.Syntax coqutil.Macros.WithBaseName.
Require Import Coq.Strings.String Coq.Lists.List.
From AizelinController Require Import ControllerCode.
Import ListNotations.
Local Open Scope string_scope.
Definition prog : list (string * Syntax.func) :=
  [("ctl_dist", ctl_dist); ("ctl_sat", ctl_sat); ("ctl_ok", ctl_ok); ("ctl_cmd", ctl_cmd); ("ctl_step", ctl_step)].
Redirect "controller_c_out" Compute (ToCString.c_module prog).
