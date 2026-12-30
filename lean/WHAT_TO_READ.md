# Guide to the proof

Theorem numbers as in version 1 of the [paper](https://doi.org/10.5281/zenodo.25783681). Comments in the folders `BoltzmannRelaxation` and `GasFollowsEuler` use the numbers of the two companion papers. The library contains Theorems 1.1, 1.2, 1.3, 2.2, 6.1, 8.1 and 8.5, Corollaries 1.4 and 7.2 and Propositions 4.1 and 6.2. The other main results are not in Lean, the [README](README.md) lists them. The [claim map](CLAIM_MAP.tsv) lists the single entry points.

## Start with the statements

[Theorems](DiffusionWaves/Theorems.lean) has one theorem for each result, in the namespace `DiffusionWaves.Results`. They have no hypotheses besides the ones in the paper. The bounds P and h are taken positive, and every datum with finite norm and finite entropy has such bounds. Solutions are measurable functions of (t, x, v). The notions behind them are in a few files:

- [BoltzmannRelaxation/Defs](BoltzmannRelaxation/Defs.lean): velocities `Vec3`, the hard-sphere operator `Q` with the uniform probability measure on the sphere, the Maxwellians, and the weight `ang v` = (1 + |v|²)^(1/2). These are the definitions of the first companion paper.
- [GasFollowsEuler/Defs](GasFollowsEuler/Defs.lean): the norm `phaseNorm`, the relative entropy `relEnt` and solutions `IsSolution`, from the second companion paper.
- [DiffusionWaves/Defs](DiffusionWaves/Defs.lean): `eqGas ρ U θ` is the gas that is the Maxwellian with density ρ, mean velocity U and temperature θ at every point.
- [Mirror](GasFollowsEuler/Steps/Mirror.lean) and [Wall/Defs](DiffusionWaves/Wall/Defs.lean): the half space x > 0, the norm `mirrorNorm` and the entropy `mirrorEnt` there, and solutions `IsWallSolution` above a wall with Maxwell's boundary condition.

Some points for the comparison with the paper:

- The norm and the relative entropy have values in [0, ∞]. An infinite value is never replaced by zero. The integrand of the relative entropy is not negative.
- `IsSolution 1 p 0 (Ici 0) f f₀` is a solution for all t ≥ 0 with the datum f₀. It asks that Q(f, f) is integrable along almost every free path on each interval [0, t], and that f is the integral. This is the same as absolute continuity together with the equation almost everywhere. The exceptional set of paths does not depend on the time.
- Bounds P for the norm and h for the entropy are given first, and the constants depend on them. So a statement for all data with these bounds has one constant.
- `IsWallSolution` follows almost every free path as long as it stays in the open half line. If such a path begins or ends at the wall, the limit there is the value of f on the wall. The boundary condition holds for almost every time and velocity. The function `mirrorV` changes the sign of the first component of the velocity, `wallFlux` is the number j_M and `hitFlux` the flux of the gas that hits the wall.

The comments above the theorems are short summaries, and the Lean statements are what is proved. Hypotheses that some comments leave out:

- Proposition 4.1 (iii): M has the mean velocity zero, and vᵢ (f₀ − M) is integrable with an integral different from zero for i = 2 or i = 3. The entropy H(f₀ | M) is finite.
- Proposition 6.2 (ii): M has the mean velocity zero, (1 + |v|²)(f₀ − M) is integrable, and the integral of v₂ (f₀ − M) or of v₃ (f₀ − M) is not zero. These are the momenta parallel to the layers.
- Theorem 8.1: the datum has a finite relative entropy, H(f₀ | M) ≤ h, and ‖f₀‖ₚ ≤ P, both taken over x > 0. The wall is at rest, so M has the mean velocity zero.

[Examples](DiffusionWaves/Examples.lean) describes in words a datum with finite norm and finite relative entropy: a layer without gas in a gas that is M everywhere else. It is a comment, not a checked statement.

## How the proof goes

1. **The line.** [Bound](DiffusionWaves/Line/Bound.lean) and [BoundAny](DiffusionWaves/Line/BoundAny.lean) prove Theorem 2.2 with estimates of the companion papers in strips that move with a particle. [Entropy](DiffusionWaves/Line/Entropy.lean) is Lemma 2.1 for M with the mean velocity zero. [Shift](DiffusionWaves/Line/Shift.lean) passes to other mean velocities.
2. **Convergence.** [Theorem11](DiffusionWaves/Line/Theorem11.lean) proves Theorem 1.1, and [Close](DiffusionWaves/Line/Close.lean) proves Lemma 4.2.
3. **Lower bounds.** [LowerClass](DiffusionWaves/Line/LowerClass.lean), [LowerMass](DiffusionWaves/Line/LowerMass.lean) and [LowerMomentum](DiffusionWaves/Line/LowerMomentum.lean) prove Proposition 4.1. Part (ii) uses the balance of the mass. Parts (i) and (iii) use the balance of the momentum in the mass coordinate, [ShearBalance](DiffusionWaves/Line/ShearBalance.lean), and the bound for its flux, [ShearStress](DiffusionWaves/Line/ShearStress.lean).
4. **The gas near M as a fluid.** [ScaleSolution](DiffusionWaves/Line/ScaleSolution.lean) and the files beside it change the units, so that M has density one, mean velocity zero and temperature one. [Splitting](DiffusionWaves/Kinetic/Splitting.lean), [Energy](DiffusionWaves/Kinetic/Energy.lean) and [Sup](DiffusionWaves/Kinetic/Sup.lean) prove Lemmas 5.2 to 5.4 in the forms used here. [FluidBounds](DiffusionWaves/Kinetic/FluidBounds.lean) belongs to Lemma 5.6: density, velocity and temperature of the gas, averaged over unit squares in time and space as in the paper, solve the equations of a viscous fluid that conducts heat, up to errors, with the estimates from (R0) to (R4) used here, in the form `NearBounds`. The structures are in [Kinetic/Defs](DiffusionWaves/Kinetic/Defs.lean) and [Fluid/Defs](DiffusionWaves/Fluid/Defs.lean).
5. **The rate.** The files in [Fluid](DiffusionWaves/Fluid) do not use the gas. The first ones start from these bounds, and Corollary 5.11 also asks that N does not jump, which Lemma 5.1 gives for the gas. [Smooth](DiffusionWaves/Fluid/Smooth.lean), [Meetings](DiffusionWaves/Fluid/Meetings.lean) and [Supremum](DiffusionWaves/Fluid/Supremum.lean) are Lemmas 5.7 to 5.9, [Stage](DiffusionWaves/Fluid/Stage.lean) and [Stages](DiffusionWaves/Fluid/Stages.lean) are Proposition 5.10 and Corollary 5.11, and [Steep](DiffusionWaves/Fluid/Steep.lean) is Lemma 5.12. The stages use q = 20, as in the paper. [Normalized](DiffusionWaves/Rate/Normalized.lean) combines them, and [Theorem12](DiffusionWaves/Rate/Theorem12.lean) returns to the units of the paper and proves Corollary 1.4.
6. **Localized disturbances.** [GasLate](DiffusionWaves/Kinetic/GasLate.lean) collects the bounds for late times. [BackExists](DiffusionWaves/Fluid/BackExists.lean) and [BackBounds](DiffusionWaves/Fluid/BackBounds.lean) construct the density that runs backward along a wave, for the drifts used here, and prove its bounds (Lemma 6.4). [LateLinear](DiffusionWaves/Fluid/LateLinear.lean), [LateCross](DiffusionWaves/Fluid/LateCross.lean) and [Primitive](DiffusionWaves/Fluid/Primitive.lean) belong to Lemmas 6.5 and 6.6 and Proposition 6.7: the integrals of the waves over intervals stay bounded. [LocalNormalized](DiffusionWaves/Rate/LocalNormalized.lean) contains the doubling argument for the distance to M, and [LocalTheorem](DiffusionWaves/Rate/LocalTheorem.lean) proves Theorem 6.1.
7. **The five waves.** [FiveWavesDefs](DiffusionWaves/Rate/FiveWavesDefs.lean) defines the five numbers and the waves, and [ViscosityDefs](DiffusionWaves/Kinetic/ViscosityDefs.lean) the viscosity and the heat conduction. [EnergyZero](DiffusionWaves/Fluid/EnergyZero.lean), [CrossZero](DiffusionWaves/Fluid/CrossZero.lean) and [LinearZero](DiffusionWaves/Fluid/LinearZero.lean) are Lemmas 7.3 and 7.4 for the fluid. [PrimitivesConverge](DiffusionWaves/Fluid/PrimitivesConverge.lean) and [BecomesWaves](DiffusionWaves/Fluid/BecomesWaves.lean) are Propositions 7.5 and 7.6 for the fluid. [GasFollows](DiffusionWaves/Rate/GasFollows.lean) returns to the gas, [TheoremFive](DiffusionWaves/Rate/TheoremFive.lean) proves Theorem 1.3 and [CorollaryLimit](DiffusionWaves/Rate/CorollaryLimit.lean) Corollary 7.2. Proposition 6.2 follows in [LocalOptimal](DiffusionWaves/Rate/LocalOptimal.lean) and [LocalExact](DiffusionWaves/Rate/LocalExact.lean).
8. **The wall.** [Wall/Defs](DiffusionWaves/Wall/Defs.lean) defines solutions above the wall. [Unique](DiffusionWaves/Wall/Unique.lean), [LocalExistence](DiffusionWaves/Wall/LocalExistence.lean) and [Global](DiffusionWaves/Wall/Global.lean) give one solution for all times. [Entropy](DiffusionWaves/Wall/Entropy.lean) proves that the entropy does not increase, [Collisions](DiffusionWaves/Wall/Collisions.lean) is Lemma 8.2, [Growth](DiffusionWaves/Wall/Growth.lean) and [UniformBound](DiffusionWaves/Wall/UniformBound.lean) bound the norm with numbers that do not depend on α, and [CloseMean](DiffusionWaves/Wall/CloseMean.lean) and [CloseNorm](DiffusionWaves/Wall/CloseNorm.lean) give the convergence. [Theorem81](DiffusionWaves/Wall/Theorem81.lean) puts them together.
9. **The time far from M.** [Korn](DiffusionWaves/Wall/Korn.lean) proves the inequality behind Lemma 8.7 with an explicit form of Bogovskii's operator on a square. [Nine](DiffusionWaves/Wall/Nine.lean) is Lemma 8.8, by estimates like those of Lemma 8.6, [Back](DiffusionWaves/Wall/Back.lean) is Lemma 8.9, and [TotalTime](DiffusionWaves/Wall/TotalTime.lean) proves the bound in Theorem 8.5.

The optimal exponent in Theorem 8.5 is proved in [Optimal](DiffusionWaves/Wall/Optimal.lean), with the datum from [OptimalAuxE](DiffusionWaves/Wall/OptimalAuxE.lean). It is the layer of Proposition 4.1 (i), far away from the wall.

## Where the formal proof differs from the printed one

The fifteen compared statements correspond to the printed results. Supporting lemmas are given in the forms used here, and the rows of the claim map refer to these forms:

- **Lemmas 2.1, 4.2 and 5.1** are stated for M with the mean velocity zero. The theorems pass to other mean velocities by a moving frame.
- **Proposition 4.1, the flux.** `shearFlux_young` is a bound for one distribution of velocities with entropy production D: the flux is at most A/k + k D for every k > 0.
- **Lemma 5.2.** `split_exists` constructs the splitting. The structure `Split` holds the bounds for the rough part, the smooth part and the source. The equation of the rough part and its uniqueness are not part of the statement, and the number γ may depend on P and h.
- **Lemma 5.6.** `NearBounds` leaves out some of the printed bounds. In (R0) it bounds only 𝖴 and its first derivative. At the time t₀ the sum of the squared L² norms of the first two derivatives of 𝖴 in y is at most C N₀⁴. In (R2) the integrals of the squared L² norms of ∂_y³𝖴 and ∂_tℛ are left out, and in (R3) the third derivative is the one of u alone.
- **Lemmas 5.7 to 5.9 and 5.12, Proposition 5.10 and Corollary 5.11** are stated for each flow with `NearBounds`. Corollary 5.11 has the hypothesis `NoJump`: the function N does not jump from small values over a fixed number. For the gas it follows from Lemma 5.1.
- **Lemma 6.3** is a part of the structure `LateFlow`. The function J\* there is a function above |∂_y𝖴| + |∂_y²𝖴| + |ℛ| with the bounds that the proofs need.
- **Lemma 6.4.** `exists_backDensity` asks that all mixed derivatives of the drift are bounded. This is proved for the drifts used here.
- **Proposition 6.7.** `primitives_bounded` speaks of the fluid: if the integrals of the five waves over all intervals are bounded at one late time, they stay bounded. The printed primitives, with their normalization in time, are not part of the statement.
- **Lemmas 7.3 and 7.4 and Propositions 7.5 and 7.6** are stated for a fluid with `LateFlow` whose amplitude is of the order t^(−1/2). The propositions also assume that the five waves are integrable, that their integrals over intervals are bounded, and that their total integrals converge, and Proposition 7.6 takes the bounds `QuietFlow` as well. [TheoremFive](DiffusionWaves/Rate/TheoremFive.lean) proves all this for the gas.
- **Lemma 8.6** has no statement of its own. Estimates like the printed ones are steps in the proof of Lemma 8.8, `wall_scales`. They use five of nine dual coefficients in place of the orthogonal projection.
- **Lemma 8.7.** `korn_square` is the inequality for square integrable functions with controlled weak derivatives. In the proof of Lemma 8.8 it gives a bound by the entropy production for the five coefficients used there, and not for the printed ones of the orthogonal projection.

Some proofs take another way:

- **Theorem 1.1.** The second companion paper shows that rarefaction waves survive disturbances of any size once they are old enough. A Maxwellian is such a wave with two equal states. It has every age, so a shift of the time gives the theorem.
- **Lemma 5.3.** One skew form in nine moments takes the place of the nine dual functions. The time derivative of the smooth part satisfies an integrated equation of its own, so no difference quotients are needed.
- **Lemma 6.4.** The bound for the backward density comes from a maximum principle, and the bounds for its derivatives from the entropy relative to a backward Gaussian.
- **Section 6.1.** The function J\* and the terms of the errors are chosen point by point at least cost, so one choice serves all time intervals. The errors use a quadratic form in the moments in place of the local Maxwellian.
- **Theorem 6.1, the sound waves.** One corrected wave takes the place of the single estimates for the reflection by the entropy and by the other sound wave.
- **Theorem 8.1, uniqueness.** The weight decays in x and has a second part for the particles that move to the wall. One inequality at the wall is enough, and no bound for the values at the wall is used.
- **Theorem 8.1, existence.** The solution for a short time is the limit of a monotone iteration between a lower and an upper function. The balance of their difference shows that the two limits are equal.
- **Theorem 8.1, convergence in the norm.** The proof is direct: over each time window the bound for the distance improves by a fixed amount, and finitely many windows are enough.
- **Lemma 8.6.** The spectral gap on a ball follows from the one on the whole space and one collision step, without a compactness argument.
- **Lemma 8.7.** Bogovskii's operator on the unit square is written as an explicit mean over segments, and its bound comes from the Fourier transform. No theorem is cited for it.
- **Lemma 8.9.** The source along the paths is bounded by the mean distance to M, and the entropy production is not needed there.

## Results of the literature that are proved here

The structure `CitedInputs` in [Interface](GasFollowsEuler/Interface.lean) states five published theorems, and many lemmas take it as an argument `H`. [Cited](DiffusionWaves/Cited.lean) proves it. So no final theorem depends on it.

- **Carleman's representation** follows from two changes of variables, u = cos 2ψ on the sphere and polar coordinates in a quarter plane.
- **Zhu's Lemma 4.1** follows from it with a pointwise inequality of Young.
- **The regularity of the gain term**: it is a superposition of spherical means, and a spherical mean of the radius r > 0 of a function in L¹ and L² gains one derivative in L² with the constant 1/r.
- **Collision invariants**: second differences of a measurable invariant are constant almost everywhere.
- **Velocity averaging** for bounded sequences on the line, in the form named in the claim map, has a short proof in L² without the Fourier transform.
