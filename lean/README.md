<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Proved are Theorems 1.1, 1.2, 1.3, 2.2, 6.1, 8.1 and 8.5, Corollaries 1.4 and 7.2 and Propositions 4.1 and 6.2. No result of others is assumed, and there are no custom Lean axioms. The other main results of the paper are not in Lean, the one wave above a wall (Theorem 1.5) and the theorems on the viscous fluid (Section 9) among them. The full list is below. Some supporting lemmas have a narrower form in Lean than in the paper, which is enough for these proofs. The [guide](WHAT_TO_READ.md) names the differences.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The proof library builds and its terms pass Lean's kernel. | Passed |
| nanoda | An independent checker verified the exported proofs of the fifteen compared theorems. | Passed |
| Comparator | All fifteen compared theorems match the stated Lean declarations in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hard_sphere_gas_diffusion_waves/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.
In the folders `BoltzmannRelaxation` and `GasFollowsEuler` the numbers are those of the two companion papers.

# Localized Planar Disturbances of a Hard-Sphere Boltzmann Gas, However Large, End as Five Diffusion Waves, and Above a Wall as One Sound Wave

Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hard_sphere_gas_diffusion_waves).

The proof builds on our two companion papers [*Hard-sphere Boltzmann gases varying in one direction relax exponentially fast, however far from equilibrium they start*](https://doi.org/10.5281/zenodo.25767900) and [*A Planar Hard-Sphere Boltzmann Gas Follows Euler's Equations Until the First Shock, However Far From Local Equilibrium It Starts*](https://doi.org/10.5281/zenodo.25790940). The enclosed definitions and lemmas come from the two companion papers cited above. This verification covers the results of the present paper listed below.

## What is proved

The gas consists of hard spheres. Its state depends on one space variable x ∈ ℝ, on the time and on the velocity v ∈ ℝ³. M is a Maxwellian with positive density. The norm ‖g‖ₚ is the essential supremum of (1 + |v|²)^(p/2) |g|, always with p > 6, and H(f | M) is the entropy of f relative to M. A solution is nonnegative and measurable, bounded in this norm on bounded time intervals, and along almost every free path it is the integral of its derivative. Equality of solutions is equality almost everywhere. Above a wall the norm and the entropy are taken over x > 0.

The fifteen declarations below have the prefix `DiffusionWaves.Results`. The independent [statement file](RegistryChallenge.lean) has fifteen open proof bodies, and the short files in [RegistryChallenge](RegistryChallenge) repeat the definitions that it needs. None of them imports the proof library. The [solution](RegistrySolution.lean) imports their proofs.

Throughout, f₀ is nonnegative and measurable with finite norm, P, h and K₀ are positive, and a solution means a solution for all t ≥ 0 with the datum f₀. A finite norm does not make the entropy H(f₀ | M) finite, so each row that needs a bound for the entropy names it. Only Corollary 1.4 speaks of solutions for t ≤ 0. The wall is at rest, so above the wall M has the mean velocity zero.

| Printed result | Lean declaration | Conclusion |
|---|---|---|
| Theorem 1.1 | `theorem_1_1` | Let f₀ ≥ 0 be measurable with ‖f₀‖ₚ ≤ P and H(f₀ \| M) ≤ h. There is exactly one solution for all times. Its norm is at most W for all t ≥ 0, and ‖f(t) − M‖ₚ → 0. The number W depends only on p, M, P and h. |
| Theorem 1.2 | `theorem_1_2` | With one constant C for all data with ‖f₀‖ₚ ≤ P and H(f₀ \| M) ≤ h: ‖f(t) − M‖ₚ ≤ C t^(−1/4) for t ≥ 1, the sum over k of the suprema of t ‖f(t) − M‖ₚ⁴ over [2ᵏ, 2ᵏ⁺¹] is at most C, the integral of ‖f(t) − M‖ₚ⁴ over all times is at most C, and t^(1/4) ‖f(t) − M‖ₚ → 0 for each solution. |
| Theorem 1.3 (Theorem 7.1) | `theorem_1_3` | Let M have density one, mean velocity zero and temperature one, and let (1 + \|v\|²)(f₀ − M) be integrable. Then t^(1/2) ‖f(t) − M − f\*(t)‖ₚ → 0, where f\* is the sum of two sound waves, a wave of heat and two shear waves. The waves are explicit. They depend on the datum only through the five numbers m₊, m₋, m_S, m₂ and m₃. |
| Corollary 1.4 | `corollary_1_4` | A solution for all t ≤ 0 whose norm and relative entropy are bounded is equal to M. |
| Theorem 2.2 | `theorem_2_2` | Let H(f₀ \| M) ≤ h. Then sup ‖f(t)‖ₚ ≤ C′ max{1, ‖f₀‖ₚ}, and the upper limit of ‖f(t)‖ₚ for t → ∞ is at most C∞. Both numbers depend only on p, M and h. |
| Proposition 4.1 (i) | `proposition_4_1_class` | For each h ∈ (0, 1] and t ≥ 1 there is a datum with H(f₀ \| M) ≤ h and ‖f₀‖ₚ ≤ ‖M‖ₚ + C h^(1/2) t^(−1/4) for which ‖f(t) − M‖ₚ ≥ c h^(1/2) t^(−1/4). The numbers c and C depend only on p and M. So the exponent 1/4 is the best possible for a class of data. |
| Proposition 4.1 (ii) | `proposition_4_1_mass` | Let H(f₀ \| M) be finite. If f₀ − M is integrable and its integral is not zero, then ‖f(t) − M‖ₚ ≥ c t^(−2) for all large t. |
| Proposition 4.1 (iii) | `proposition_4_1_momentum` | Let H(f₀ \| M) be finite. If M has the mean velocity zero and vᵢ (f₀ − M) is integrable with an integral different from zero, i = 2 or 3, then t ‖f(t) − M‖ₚ → ∞. |
| Theorem 6.1 | `theorem_6_1` | Let ‖f₀‖ₚ ≤ P and H(f₀ \| M) ≤ h, and let the excess of mass, of each component of the momentum and of energy in every interval of x be at most K₀ in absolute value. Then ‖f(t) − M‖ₚ ≤ C t^(−1/2) for t ≥ 1, with one constant C for all such data. C depends only on p, M, P, h and K₀. |
| Proposition 6.2 (i) | `proposition_6_2_class` | If P > ‖M‖ₚ, the exponent 1/2 in Theorem 6.1 is the best possible: for all large t there is a datum with the bounds P, h and K₀ of Theorem 6.1 for which ‖f(t) − M‖ₚ ≥ c t^(−1/2). |
| Proposition 6.2 (ii) | `proposition_6_2_momentum` | If M has the mean velocity zero, (1 + \|v\|²)(f₀ − M) is integrable and the total momentum in a direction parallel to the layers is not zero, then ‖f(t) − M‖ₚ ≥ c t^(−1/2) for all large t. |
| Corollary 7.2 | `corollary_7_2` | For data as in Theorem 1.3 the limit of t^(1/2) ‖f(t) − M‖ₚ exists. It is a function of p and the five numbers only, and it is zero if and only if all five are zero. |
| Theorem 8.1 | `theorem_8_1` | The gas fills x > 0 above a wall with Maxwell's boundary condition, α ∈ [0, 1], and the wall has the temperature and the velocity of M. Let ‖f₀‖ₚ ≤ P and H(f₀ \| M) ≤ h. There is exactly one solution for all times, its norm is bounded, and ‖f(t) − M‖ₚ → 0. The bound for all times depends only on p, M, P and h, and the one for the upper limit only on p, M and h. Neither depends on α. |
| Theorem 8.5, the bound | `theorem_8_5` | For all data with ‖f₀‖ₚ ≤ P and H(f₀ \| M) ≤ h, all α ∈ [0, 1] and all λ > 0, the set of times t ≥ 0 with ‖f(t) − M‖ₚ > λ has at most the measure C λ^(−4). The number C depends only on p, M, P and h. |
| Theorem 8.5, the exponent | `theorem_8_5_optimal` | The exponent four is optimal: if P > ‖M‖ₚ, then for each small λ and every α there is a datum with ‖f₀‖ₚ ≤ P and H(f₀ \| M) ≤ h for which the set of times with ‖f(t) − M‖ₚ > λ has at least the measure c min{1, h}² λ^(−4). The number c depends only on p and M. |

The bounds P and h are positive numbers and need not be small. If P is smaller than ‖M‖ₚ, no datum satisfies both bounds, in the paper as well, and the statements for such P are empty. [Examples](DiffusionWaves/Examples.lean) describes a datum that satisfies these bounds when P and h are large enough: a layer without gas in a gas that is M everywhere else. The example is a comment there, not a checked statement.

## What is not in Lean

- Theorem 1.5 (Theorem 10.1): the one sound wave above a wall that is not a mirror,
- Proposition 5.14: one datum for which the rate t^(−1/4) is almost attained at arbitrarily late times,
- Theorems 9.1, 9.2 and 9.3: the rates and the three waves for the compressible Navier–Stokes equations on the line,
- Theorems 10.2 and 10.3: the two rates above a wall that is not a mirror,
- Theorems 16.1 and 16.2: the rates and the one wave for the compressible Navier–Stokes equations above a wall.

## Mathematical inputs

There are none besides Lean's three standard axioms and Mathlib. The proofs use five results from the literature on the collision operator and on velocity averaging. They are proved here as well:

- Carleman's representation of the gain term, in the form of [Zhu](https://arxiv.org/abs/2612.02164), and Zhu's weighted bound for the gain term, with a remainder from large velocities ([CitedCarleman](GasFollowsEuler/Steps/CitedCarleman.lean), [CitedGainLoss](GasFollowsEuler/Steps/CitedGainLoss.lean)),
- the gain term gains one derivative in L², from Bouchut and Desvillettes, for g ≥ 0 with (1 + |v|)² g in L², stated for differences of translates ([CitedRegularity](GasFollowsEuler/Steps/CitedRegularity.lean)),
- measurable collision invariants are the classical ones ([CitedMaxwellians](GasFollowsEuler/Steps/CitedMaxwellians.lean)),
- velocity averaging for free transport on the line, for nonnegative functions with a common bound that converge weakly-\*, and continuous test functions of v with compact support ([CitedAveraging](GasFollowsEuler/Steps/CitedAveraging.lean)).

The [proof guide](WHAT_TO_READ.md) says how the proof goes. The [claim map](CLAIM_MAP.tsv) lists the compared statements and the supporting ones. The constants are not explicit.

## How to verify

Install [Lean via elan](https://lean-lang.org/install/), Git, Bash and Python 3. Use a Linux environment that supports Lake's comparator sandbox. In this directory run

```sh
bash scripts/check.sh
```

The script checks the source hashes, builds the proof library with the pinned toolchain and Mathlib, prints the fifteen theorem types and their axiom dependencies, and runs Lake Comparator. On success it ends with `PASS: fifteen proofs match the fifteen Lean statements.` The expected placeholder warnings concern only the fifteen comparison statements.

Copyright (C) Dave Goel 2026–now. All rights reserved.
