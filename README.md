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
  <img alt="aizelin-controller: the nominal command goes through a safety filter proved on an integer model; its bedrock2 code is proved to conform; the binary is not covered by the theorems" src="docs/img/how-it-works.en.svg" width="640">
</p>

## Status
`spec/Controller.v`: integer model (plant, stopping distance, filter) and proofs, axiom-free, under the hypotheses 0 ≤ D < U and 2·margin ≤ L (track long enough for the fallback, see the design document):
- `filter_safe`, `run_in_track`: whatever the nominal command and the admissible disturbance, a filtered step preserves the invariant, and a cart starting at rest on the track stays on it.
- `filter_minimal`: the filter intervenes only if some admissible disturbance would leave the invariant.
- `safe_iff_viable`: the invariant is exactly the set of states from which a bounded control law can keep the track.

`spec/TestController.v`: computed executions (`vm_compute`), and track departures for two weakened guards.

`src/ControllerCode.v`: the filter in bedrock2, 241 RV32IM instructions (964 bytes). Conformance proof: `proofs/CtlStep.v`.

Details: [docs/conception.en.md](docs/conception.en.md).

## Build
On Linux or WSL, Rocq 9.2:
- `bash scripts/build.sh`: model and model proofs.
- `bash scripts/build-impl.sh`: bedrock2, with `DEPS` pointing to a built bedrock2 (commit f3d6551, with coqutil and riscv-coq).
- `bash tools/test/run.sh`: cross test under qemu-user (C emitted by bedrock2 and compiled by gcc; 18,000 steps identical to a Python rewrite of the model).

## Limits
Discrete model: safety holds at the sampling instants; no continuous dynamics, sensor latency or noise. Parameters are bounded for 32-bit arithmetic (L ≤ 32767, U ≤ 8191). The theorems are about the bedrock2 code; the compiler correctness theorem is not instantiated on this filter (the binary is not covered). This version contains no execution on the Aizelin processor.

The proofs were rebuilt from a fresh clone for this release; the emulator test was not replayed.

## License
[Apache License 2.0](LICENSE): free use, including commercial; patent license included.
