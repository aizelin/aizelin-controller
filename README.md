> **This project has moved** to [aizelin-modules/controller](https://github.com/aizelin/aizelin-modules/tree/main/controller). This repository is archived.

<div align="center">

# aizelin-controller

[Français](README.fr.md) · **English**

**A safety filter for a cart on a track, proved in Rocq.**<br/>
Whatever the nominal command and the admissible disturbance, the cart stays on the track (in the model).

[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)
![Rocq: 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![RV32IM: bedrock2](https://img.shields.io/badge/RV32IM-bedrock2-283272)

[How it works](#how-it-works) · [Status](#status) · [Build](#build) · [Limits](#limits)

</div>

---

## How it works

<p align="center">
  <img alt="aizelin-controller: the nominal command goes through a safety filter proved on an integer model; its bedrock2 code and the compiled RV32IM binary, control loop included, are proved to conform on the riscv-coq semantics; the hardware is not covered by the theorems" src="docs/img/how-it-works.en.svg" width="640">
</p>

## Status
`spec/Controller.v`: integer model (plant, stopping distance, filter) and proofs, axiom-free, under the conditions below:
- `filter_safe`, `run_in_track`: whatever the nominal command and the admissible disturbances, the invariant is preserved (`filter_safe`) and a cart starting at rest on the track stays on it at every step (`run_in_track`).
- `filter_minimal`: the filter replaces the saturated command only if some admissible disturbance would leave the invariant.
- `safe_iff_viable`: the invariant is exactly the set of states from which a bounded control law, which does not see the coming disturbance, can keep the track.

Conditions: |u| ≤ U, |d| ≤ D, 0 ≤ D < U and a track long enough for the fallback, 2·margin ≤ L (margin = 2D + stopping distance from speed 2D).

`spec/TestController.v`: computed executions (`vm_compute`), and track departures for two weakened guards.

`spec/NoisyController.v`: imperfect sensor, for the specification only (not the code or the binary, which implement the exact-sensor filter), axiom-free:
- `nrun_in_track`: if the measurement error is bounded (e on position, f on speed) and 2·M + 2e ≤ L, with M = 2(D+f) + stopping distance from speed 2(D+f), a strengthened filter keeps the cart on the track at every step from any state in the invariant, for every nominal command and every admissible disturbance.
- `safe_iff_nviable`: under the same condition, the invariant is the same as with an exact sensor; noise costs overridden commands and a longer track.
- `drun_in_track`: same guarantee when the noisy measurement arrives one step late; the condition is the one above with errors e+f+D and f+D, and the initial estimate is within these bounds.

`spec/TestNoisyController.v`: with an error of one unit, or a one-step delay, the exact-sensor filter leaves the track; the strengthened filter stays on it.

`src/ControllerCode.v`: the filter in bedrock2, 241 RV32IM instructions (964 bytes). Conformance proof, from a state in the invariant: `proofs/CtlStep.v`.

`proofs/ControllerE2E.v`, theorem `ctl_step_binary`: on the binary compiled by bedrock2's verified compiler, executed by the riscv-coq semantics, one call of `ctl_step` from a state in the invariant returns to its caller, writes the model's `filter` command, and the next state stays in the invariant and on the track for every admissible disturbance. Axioms: propositional and functional extensionality. Hypotheses (loading, stack, memory separation, ABI): [docs/conception.en.md](docs/conception.en.md#theorem-on-the-binary).

`proofs/ControllerWitness.v`: a concrete initial state satisfies every hypothesis; computed execution of the binary from that state: 283 steps and command −100 when the guard intervenes, 244 steps and nominal command 37 otherwise.

`src/ControllerBoot.v` and `proofs/ControllerLoop.v`: 11 instructions of boot code and the control loop from reset, in closed loop with the cart, which starts in the invariant. At every reached step the cart stays on the track (`loop_safe`), the program always ends up publishing a command (`loop_progress`) and, for every sequence of admissible disturbances and nominal commands, there exists an execution from reset that reaches the state given by the model (`loop_follows_model`). Environment and invariant: [docs/conception.en.md](docs/conception.en.md#loop-and-startup).

`proofs/ControllerLoopWitness.v`: a concrete reset state satisfies every hypothesis, and boot code that does not call the filter drives the cart off the track.

The binary made of these 241 instructions (`binary_ctl`) has been run by the Aizelin processor in RTL simulation, with no mismatch against the model on 56,355 calls: [tools/rtl](tools/rtl/README.md). The theorems above are about the riscv-coq semantics, not about this RTL.

Details: [docs/conception.en.md](docs/conception.en.md).

## Build
On Linux or WSL, Rocq 9.2:
- `bash scripts/build.sh`: model and model proofs.
- `bash scripts/build-impl.sh`: bedrock2 code, proofs and theorems on the binary and on the loop, with `DEPS` pointing to a built bedrock2 including its compiler (commit f3d6551, with coqutil and riscv-coq).
- `bash tools/test/run.sh`: cross test under qemu-user (C emitted by bedrock2 and compiled by gcc; 18,000 steps identical to a Python rewrite of the model).
- `bash tools/rtl/run.sh`: execution on the processor RTL, compared with the Rocq model; needs Verilator and the processor repository, see [tools/rtl](tools/rtl/README.md).

## Limits
Discrete model: safety holds at the sampling instants; no continuous dynamics. Bounded sensor noise and a one-step delay are covered only in the specification (`spec/NoisyController.v`): the bedrock2 code, the binary and the loop assume an exact, undelayed measurement, and their guarantee does not hold otherwise. Parameters are bounded for 32-bit arithmetic (L ≤ 32767, U ≤ 8191). In closed loop, the cart moves by one step per published command, after an arbitrary delay: no timing guarantee (neither period nor deadline). The environment is an assumption: it acts only when `strobe` = 1, writes only the sensor and `strobe`, and provides the exact state and a disturbance |d| ≤ D. The machine is that of riscv-coq, without interrupts or devices, not the hardware: no theorem links these results to the RTL. The `ctl_step` call is tested in RTL simulation, without the loop's boot code; no run on a board. The C output compiled by gcc is covered only by the cross test. The scripts check axioms through the `Print Assumptions` commands present in the files; `safe_rest`, `backup_safe` and `filter_safe` have none of their own and are covered through `run_in_track`, which uses them.

The proofs were rebuilt from a fresh clone for this release, and the emulator test was replayed. The RTL simulation and its counter-tests were not replayed: their results are those recorded in [tools/rtl](tools/rtl/README.md), for the same filter source.

## License
[Apache License 2.0](LICENSE): free use, including commercial; patent license included.
