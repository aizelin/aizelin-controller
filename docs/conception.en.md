[Français](conception.md) · **English**

# Design

## System
A cart on a track [0, L], discrete time, integers. State: position `x`, velocity `v`. Command `u` (acceleration, |u| ≤ U); disturbance `d` (|d| ≤ D, chosen by an adversary, unknown when the command is issued) with 0 ≤ D < U.

One step: `v' = v + u + d`, then `x' = x + v'`.

## Safety property
From a state in the invariant (any rest state on the track) and under the parameter condition below, the cart never leaves the track (0 ≤ x ≤ L) at the sampling instants, for every admissible disturbance sequence and whatever the nominal command is (tuned loop, joystick, neural network: an arbitrary input).

## Invariant
At maximal braking the guaranteed deceleration is b = U − D. The distance still covered from velocity w is the sum of the velocities of the braking steps: dist(w) = (w − b) + (w − 2b) + … (positive terms), that is, with n = ⌊w / b⌋, dist(w) = n·w − b·n(n+1)/2.

`safe(x, v)`: dist(−v) ≤ x and x + dist(v) ≤ L. The cart can still stop before either wall.

## Filter
The saturated nominal command is applied if both extreme disturbances (d = −D and d = D) keep the state in `safe` (the next state is monotone in d, so the extremes are enough). Otherwise the backup aims at velocity D towards the middle of the track.

Parameter condition: 2·margin ≤ L, with margin = 2D + dist(2D). It guarantees that the backup preserves `safe` everywhere, including near a wall when the cart has to head back.

## What is verified
- Initial state: every resting state on the track satisfies `safe` (`safe_rest`).
- All paths: the backup preserves `safe` for every d (`backup_safe`), hence so does the filter (`filter_safe`), hence every execution stays on the track (`run_in_track`).
- Exactness of the guard: the filter overrides the command only if some admissible disturbance would leave `safe` (`filter_minimal`).
- Maximality: outside `safe`, a constant disturbance drives the cart off the track under any control law (`safe_iff_viable`). The invariant is therefore not a conservative approximation: it is the largest safe set.

## Imperfect sensor (specification only)
`spec/NoisyController.v`: the filter only sees a measurement (xm, vm) with |xm − x| ≤ e and |vm − v| ≤ f, errors chosen at each step by the adversary. The bedrock2 code, the binary and the loop implement the exact-sensor filter: what follows is not about them.

- Invariant: `safe`, unchanged, on the true state.
- Guard: the command is accepted if every state compatible with the measurement stays in `safe`; two corners suffice, (xm − e, vm − f) with d = −D and (xm + e, vm + f) with d = D (`nokb_exact`, `nfilter_minimal`).
- Backup: aim for speed D + f towards the middle, instead of D. The true speed obtained is then between 0 and 2(D + f), or braking is maximal (`nbackup_safe`).
- Condition: 2·M + 2e ≤ L, with M = 2(D + f) + dist(2(D + f)). It is sufficient; its necessity is not studied.
- Results: `nfilter_safe`, `nrun_in_track`; `safe_iff_nviable`: under this condition, `safe` is also the set of states from which a bounded law, a function of the current measurement, keeps the track. With e = f = 0, this is the filter of `Controller.v` (`nfilter_exact_sensor`).
- One-step delay: the filter receives the measurement of the previous state and predicts the current one from its own previous command and d = 0. The error of this estimate is at most e + f + D on position and f + D on speed: the previous result applies with these bounds (`drun_in_track`). The initial estimate must satisfy them. A longer delay or a lost measurement is not covered.

Witness and faulty cases (`spec/TestNoisyController.v`, L = 100, U = 5, D = 2): from (50, 0), with a one-unit error on position only, the filter of `Controller.v` reaches (−1, −2) in 7 steps; on speed only, (−1, −5) in 6 steps. It also leaves the track with a one-step delay and an exact sensor, with or without prediction. The strengthened filter stays on the track.

## Theorem on the binary
`ctl_step_binary` (`proofs/ControllerE2E.v`) composes the proof of the bedrock2 code (`proofs/CtlStep.v`) with compiler correctness (`compiler_correct_wp`). It is about the 964 bytes `binary_ctl` and `Run.run1 RV32IM` of riscv-coq's `Minimal` machine.

Hypotheses on the initial state, for every state, address and remaining memory `R`:
- Memory: the binary at `p_funcs`, the stack region [`stack_lo`, `stack_hi`[, the 4 words at `st` (`x`, `v`, nominal command, output) and `R` are pairwise disjoint.
- Loading: `p_funcs` is a multiple of 4; the bytes of the binary are executable.
- Stack: at least 50 words, size a multiple of 4.
- ABI: `pc` = `p_funcs` (entry point of `ctl_step`), `nextPc` = `pc` + 4, `ra` = return address, a multiple of 4, `sp` = `stack_hi`, `a0` = `st`, `a1` = L, `a2` = U, `a3` = D, all 31 registers defined, leakage trace present (ghost field of riscv-coq).
- Physics: 0 ≤ D < U ≤ 8191, 0 ≤ L ≤ 32767, 2·margin ≤ L, (`x`, `v`) in `safe` (signed words).

Conclusion: after finitely many steps without failure, `pc` = return address; the fourth word is `filter`; binary, inputs and `R` unchanged; registers preserved except `ra`, temporaries and arguments; no input/output; for every |d| ≤ D the next state is in `safe` and on the track.

`proofs/ControllerWitness.v` builds a state satisfying these hypotheses, for every (`x`, `v`) in `safe`, with L = 10000, U = 100, D = 10 (`ctl_step_binary_init`), and computes two executions without using the verified compiler.

## Loop and startup
Program (`src/ControllerBoot.v`, 11 instructions at address 0, then `ctl_step` at address 44): set `sp`; then forever load the arguments, call `ctl_step` on the input/output block, write 1 to `strobe`, wait for `strobe` to go back to 0.

| Address | Content | Written by |
|---|---|---|
| 0 to 1007 | boot code and `ctl_step` | nobody |
| 1008 to 1263 | stack (64 words, 50 required) | program |
| 1264, 1268, 1272 | sensor: `x`, `v`, nominal command | environment |
| 1276 | actuator: applied command | program |
| 1280 | `strobe` | program (1), environment (0) |
| 1284, 1288, 1292 | L, U, D | nobody |

Environment: a step is possible only when `strobe` = 1, after an arbitrary delay. It reads the command `u` at 1276, chooses `d` (|d| ≤ D) and the next nominal command, moves the cart by one step (`plant`), writes the new state to the sensor and sets `strobe` back to 0. The closed-loop system interleaves these steps freely with the processor steps.

Initial state: `pc` = 0, `nextPc` = 4, 31 registers defined with arbitrary values, arbitrary stack and actuator, sensor equal to the state of the cart, in `safe` (any resting state on the track), `strobe` = 0.

Invariant: the cart is in `safe`, and the processor reaches in a finite number of steps, with `strobe` staying at 0 on the way, a waiting state (`pc` in the wait loop, `strobe` = 1, actuator equal to `filter`). The environment can therefore act only in a waiting state. It holds in the initial state (path: `sp`, one turn of the loop), on the wait loop (both instructions, before or after the environment step) and after an environment step (path: end of the wait, jump, one turn of the loop).

`strobe` stays at 0 during `ctl_step`: the compiler proof is applied to the memory without the `strobe` word, and a riscv-coq step that succeeds on a memory succeeds identically on a larger one (`proofs/ControllerFrame.v`), without touching the added addresses.

Theorems (`proofs/ControllerLoop.v`), for all L, U, D with 0 ≤ D < U ≤ 8191, 0 ≤ L ≤ 32767 and 2·margin ≤ L:
- `loop_safe`: at every step reached from reset, the cart is in `safe` and on the track, the processor does not fail, and when `strobe` = 1 the actuator holds `filter` applied to the measurement and nominal command of the sensor;
- `loop_progress`: from every reached step, a finite number of processor steps publishes a command (`strobe` = 1);
- `loop_follows_model`: for every sequence of admissible disturbances and nominal commands, there exists an execution from reset that reaches the state given by the model.

Witness and counter-proof (`proofs/ControllerLoopWitness.v`, L = 10000, U = 100, D = 10): a concrete reset state satisfies every hypothesis. From (9800, 0), with nominal command +100 and disturbance +10, the computed execution applies the nominal command, then overrides it, and reaches (9930, 20). With boot code in which two instructions copy the nominal command to the actuator without calling `ctl_step`, the same environment reaches (10130, 220), off the track.

## Weakened guards
`spec/TestController.v` computes the track departures of two variants: checking only the next position (no stopping distance), and ignoring the disturbance.

## Out of scope
The model is the model: no continuous dynamics or speed saturation. Bounded measurement noise and a one-step delay: in the specification only, not in the code or the binary. Values are integers in sensor units.
