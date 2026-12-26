# The filter run on the processor (RTL simulation)

[Français](README.fr.md) · **English**

The RV32IM binary that the bedrock2 compiler produces from [src/ControllerCode.v](../../src/ControllerCode.v) (241 instructions) is loaded into the complete Aizelin system (Kami processor and memory, Verilog) and simulated with Verilator. Every output is compared with `filter` from [spec/Controller.v](../../spec/Controller.v), evaluated by Rocq (`vm_compute`) on the same inputs; Rocq also checks that every case satisfies the hypotheses of the theorems (admissible parameters, state in the invariant).

## Run
`bash tools/rtl/run.sh`, then `bash tools/rtl/mutate.sh` (counter-tests). Tools: Rocq 9.2, `riscv64-unknown-elf-gcc`, Verilator, python3, rsync. Variables:
- `DEPS`: built bedrock2;
- `RV`: repository of the Aizelin processor;
- `SYS`: bedrock2 `system.v` (processor/integration);
- `GEN`: Verilog regenerated with `IADDR=12` (`scripts/regen-verilog.sh` of the processor repository);
- `BSC_HOME`, `W` (work directory), `JOBS`, `NRANDOM`, `SEED`.

## Results
Seed 1, 64 KiB RAM, 16 KiB instruction memory:

| | |
|---|---|
| Compared calls | 56,355: 11,955 on boundaries, 30,000 random, 14,400 in closed loop |
| (L, U, D) sets | 306 |
| Mismatches | 0 |
| Nominal command applied / saturated / backup | 13,666 / 12,424 / 30,265 |
| Cycles per `ctl_step` call | min 811, median 940, max 964 |

- Boundaries: states on the edges of the invariant, extreme speeds, middle of the track, commands on both sides of the guard thresholds, `INT_MIN` and `INT_MAX`.
- Closed loop: the track is simulated by the harness on the processor, with the computed command; the whole trajectory is compared and stays on the track.
- Cycles: measured between two memory writes around the call, cost of an empty call (316 cycles) deducted. Before each call, the registers not used by the arguments receive a non-zero value: a binary that reads a register it has not written changes the output.

## Counter-tests
Defects in `src/ControllerCode.v`, recompiled by the bedrock2 compiler and replayed on the 56,355 cases (`mutate.sh sources`):

| Defect | Differing cases |
|---|---|
| none (control) | 0 |
| stopping distance omitted at the right end | 13,906 |
| disturbance ignored | 11,357 |
| left-end guard shifted by 1 | 3,710 |
| `n * n` instead of `n * (n + 1)` | 10,821 |
| saturation at `U - 1` | 20,580 |
| middle of the track shifted by 1 | 3,975 |

All six defects are detected and every batch terminates.

Modified binaries (`mutate.sh image`): each of the 241 instructions replaced by `nop`, then 200 randomly flipped bits, 441 mutants in all. Two checks:
- the simulation compares the outputs;
- [empreinte.py](empreinte.py) runs the binary symbolically, on every path (352 for the original) and for all caller registers. It rejects a binary that writes outside its 200 bytes of stack and the output word, reads outside these and the inputs, does not restore x1 to x31, makes the output depend on anything but the inputs, leaves its code, or contains a reserved encoding or a misaligned access. `run.sh` applies it to the original binary, which is accepted.

| | `nop` | bits | total |
|---|---|---|---|
| detected by the simulation | 142 | 141 | 283 |
| no difference in simulation, rejected by `empreinte.py` | 36 | 42 | 78 |
| equivalent: accepted, same outputs as the original on every path | 63 | 17 | 80 |
| undetected | 0 | 0 | 0 |

- The 283 come from a campaign in which the free registers were zero before the call. With the non-zero registers of the current harness, the 9 serious defects were replayed (batch 000) and 6 also show a difference in simulation; neither the other 69 rejected mutants nor the whole campaign have been replayed this way.
- The 78: 9 serious defects (4 outputs depending on a caller register, 2 reads at an address taken from a caller register, 3 writes outside the footprint), 55 registers not restored, 14 others (7 reads outside the footprint, 3 misaligned accesses, 3 reserved encodings, 1 jump outside the code). Under `qemu-riscv32`, 8 of these 14 have no effect (5 reads, 3 misaligned accesses) and 6 stop the program.
- The 80 equivalent mutants also give the same outputs, registers and memory under `qemu-riscv32`, on 20,000 random inputs each.
- One binary: `python3 tools/rtl/empreinte.py $W/impl/controller-code.out [--nop K | --flip K B]`, exit code 1 if rejected, 2 if the arguments are invalid. `mutate.sh tri [LIST]` runs the static check alone.

`mutate.sh` exits with code 1 if a source defect goes undetected, or if a modified binary is neither detected nor equivalent.

## Limits
- RTL simulation: no run on a board, no clock frequency or real time measured.
- Testing, not proof: the conformance of the binary is established on the executed cases only. The theorem on the binary (`ctl_step_binary`) is about the riscv-coq semantics; no theorem composes it with the correctness of the processor.
- Inputs within the hypotheses only; outside the invariant the behaviour is not tested.
- No sensor, actuator or plant: the harness writes the inputs into memory.
- Out of scope for modified binaries: the bits not drawn (200 out of 7,712), faults over several instructions, execution time, the contents left in the 200 bytes of stack.
- The simulator, the harness, the call stub, the comparison scripts and `empreinte.py` (unproved tool; stack and arguments assumed aligned and disjoint) are assumed correct.
