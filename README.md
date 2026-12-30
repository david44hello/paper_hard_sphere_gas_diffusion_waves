# Localized Planar Disturbances of a Hard-Sphere Boltzmann Gas, However Large, End as Five Diffusion Waves, and Above a Wall as One Sound Wave

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/SFBGG.BQCLP  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25783681  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25783680

## Abstract

A gas of hard spheres is in equilibrium far from a plane layer, in which it may be very dense, very hot or absent. What remains of the layer after a long time? For the Boltzmann equation we prove that the disturbance, however large, becomes a sum of five explicit diffusion waves: two sound waves that solve the equation of Burgers, a heat wave and two shear waves. For a given equilibrium M they depend only on five numbers, which are linear in the total excess of mass, momentum and energy. For the Boltzmann equation such results are known for small disturbances, and to our knowledge this is the first for large ones. Above a wall that has the temperature and the velocity of M and is not a perfect mirror, at most one wave is left: a sound wave that runs away from the wall and depends only on the total excess of mass. The waves are of the order t⁻¹/², and the error is o(t⁻¹/²) in a supremum norm with a weight in the velocity. The state depends on one space and three velocity variables. The datum is nonnegative and bounded, with velocity decay of order greater than six, and its difference from M is integrable with the weight 1 + |v|². It may have jumps and vacuum. We also prove optimal bounds with one constant for a class of data of any size, on the line and above a given wall: the distance to M is at most C t⁻¹/⁴ for all t ≥ 1 if the norm of the datum and its entropy relative to M are bounded, and at most C t⁻¹/² if also the excess of mass, momentum and energy in every interval is bounded. To our knowledge no rate of convergence for all large times was known for large disturbances above a wall that is not a mirror. The same bounds hold for the compressible Navier–Stokes equations of an ideal gas in one space dimension, for disturbances of any size in H² on the line and in H¹ above a wall that has the temperature of the fluid far away, with specific volume and temperature bounded from below. If they are integrable, three waves are left on the line and at most one above the wall.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hard_sphere_gas_diffusion_waves/tree/main/lean (checked with Lean 4, lake comparator, and nanoda).

The formalization is partial for version 1 of the paper, proving Theorems 1.1, 1.2, 1.3 (Theorem 7.1), 2.2, 6.1, 8.1, and 8.5, Corollaries 1.4 and 7.2, and Propositions 4.1 and 6.2 unconditionally with no external results assumed, no custom Lean axioms, and no paper-specific steps assumed. Across 15 compared declarations (15 unconditional and 0 conditional) in `DiffusionWaves.Results`, Lean proves `theorem_1_1`, `theorem_1_2`, `theorem_1_3`, `corollary_1_4`, `theorem_2_2`, `proposition_4_1_class`, `proposition_4_1_mass`, `proposition_4_1_momentum`, `theorem_6_1`, `proposition_6_2_class`, `proposition_6_2_momentum`, `corollary_7_2`, `theorem_8_1`, `theorem_8_5`, and `theorem_8_5_optimal`. Some supporting lemmas have a narrower form in Lean than in the paper, which is enough for these proofs (see `lean/WHAT_TO_READ.md` for details). Not formalized: Theorem 1.5 (Theorem 10.1), Proposition 5.14, Theorems 9.1–9.3, Theorems 10.2–10.3, and Theorems 16.1–16.2. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the full map.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hard_sphere_gas_diffusion_waves/

## Contents

- `paper/hard_sphere_gas_diffusion_waves_v1.pdf`: the paper (v1, 158 pages).
- `paper/hard_sphere_gas_diffusion_waves_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization (partial).
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- `lean/`: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Third-party dependencies listed in `lean/lake-manifest.json` retain their respective licenses.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_sphere_gas_diffusion_waves/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_sphere_gas_diffusion_waves/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 09:10:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982286** (`2026-12-30 09:33:41 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_sphere_gas_diffusion_waves/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_sphere_gas_diffusion_waves/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (641 files: lean/) | RFC 3161 (DigiCert): `2026-12-30 21:45:06 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-30 21:45 UTC` (awaiting Bitcoin block confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
