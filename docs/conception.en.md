[Français](conception.md) · **English**

# Design

## System
A cart on a track [0, L], discrete time, integers. State: position `x`, velocity `v`. Command `u` (acceleration, |u| ≤ U); disturbance `d` (|d| ≤ D, chosen by an adversary, unknown when the command is issued) with 0 ≤ D < U.

One step: `v' = v + u + d`, then `x' = x + v'`.

## Safety property
The cart never leaves the track (0 ≤ x ≤ L), for every admissible disturbance sequence and whatever the nominal command is (tuned loop, joystick, neural network: an arbitrary input).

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

## Weakened guards
`spec/TestController.v` computes the track departures of two variants: checking only the next position (no stopping distance), and ignoring the disturbance.

## Out of scope
The model is the model: no continuous dynamics, sensor latency, measurement noise or speed saturation. Values are integers in sensor units.
