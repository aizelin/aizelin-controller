(** Amorce et boucle de commande, en instructions riscv-coq (RV32IM), placées à l'adresse 0 ; [ctl_step] suit à l'adresse 44.
    Bloc d'entrées-sorties (les 4 mots de [st] de [ctl_step]) : capteur [x], [v], commande nominale, puis actionneur ;
    [strobe] vaut 1 quand la commande est publiée, l'environnement le remet à 0 avec la mesure suivante. *)
From Stdlib Require Import ZArith List.
Require Import riscv.Spec.Decode riscv.Utility.InstructionCoercions.
Import ListNotations.
Local Open Scope Z_scope.

Definition ctl_base : Z := 44.
Definition stack_lo_a : Z := 1008.
Definition stack_hi_a : Z := 1264.
Definition io_a : Z := 1264.
Definition act_a : Z := 1276.
Definition strobe_a : Z := 1280.
Definition cfg_a : Z := 1284.

Definition boot_instrs : list Instruction :=
  [ IInstruction (Addi 2 0 1264);        (*  0  sp := stack_hi_a *)
    IInstruction (Addi 10 0 1264);       (*  4  boucle : a0 := io_a *)
    IInstruction (Lw 11 0 1284);         (*  8  a1 := L *)
    IInstruction (Lw 12 0 1288);         (* 12  a2 := U *)
    IInstruction (Lw 13 0 1292);         (* 16  a3 := D *)
    IInstruction (Jal 1 24);             (* 20  appel de ctl_step, en 44 *)
    IInstruction (Addi 5 0 1);           (* 24 *)
    IInstruction (Sw 0 5 1280);          (* 28  strobe := 1 *)
    IInstruction (Lw 5 0 1280);          (* 32  attente : t0 := strobe *)
    IInstruction (Bne 5 0 (-4));         (* 36 *)
    IInstruction (Jal 0 (-36)) ].        (* 40  retour à la boucle *)
