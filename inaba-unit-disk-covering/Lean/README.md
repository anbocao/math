# Covering thirteen points by disjoint open unit disks

This is a partial Lean 4 formalization. The main theorem has one explicit mathematical premise. No axiom declares that premise true. A successful build verifies the reduction and the unconditional results, including the area estimate and the negative bound for short distances. It does not finish the full integral estimate.

## Reproduce the checks

Use Lean 4.24.0 with Mathlib v4.24.0. The first two commands below fetch dependencies and the corresponding Mathlib cache. Run them from this directory in a normal Elan installation with Git access.

    lake update
    lake exe cache get
    lake build Disk13
    lake env lean Disk13.lean

Another way to check this exact source tree after preparing Mathlib is

    lake env bash check.sh

The script compiles the local modules in dependency order in a fresh temporary directory, then runs the root file. The included check.txt is the compiler output from this script with a local copy of the pinned Mathlib release already on LEAN_PATH. The release sources and binary cache are not bundled. The project was tested using the Lean command-line compiler. The downloadable Lake configuration is for setting up the same dependencies on another machine.

## Main results

* Disk13.cell_formula proves CellFormula for arbitrary distinct sites and all subsets. It bounds a single averaged cell area plus the corresponding loss by 2√3 − π. There is no cell-area assumption in the final theorems.
* Disk13.radial_only proves that the average for a nonzero displacement only depends on its norm.
* Disk13.paired_average proves A(r) ≤ −0.00048 for every 0 < r ≤ 0.006. It pairs opposite rotations and integrates the signed cost. An earlier, weaker estimate for 0 < r ≤ 0.001 is retained as Disk13.tiny_average.
* Disk13.thirteen_from_core proves coverage for all injective maps from Fin 13 to ℂ given Disk13.CoreEstimate. The latter asks for the two upper bounds of Lemma 2 only for 0.006 ≤ r ≤ 48.
* Disk13.core_of_certificate and Disk13.thirteen_from_certificate prove the sufficiency of an alternative interval certificate. The proof covers every point of each interval, even at a subdivision boundary. A full certificate remains to be supplied.

The command #print axioms in Disk13.lean reports only propext, Classical.choice and Quot.sound for the reported theorems. The type printed by #check also matters. A premise in the theorem type does not appear in its axiom list.

## What the certificate still requires

RangeProof must be constructed for the following three triples of upper bound, left endpoint and right endpoint.

| Bound | Left | Right |
|---|---|---|
| 0.0024 | 0.006 | 1.94 |
| 0.0034 | 1.94 | 2.06 |
| 0.0024 | 2.06 | 48 |

The closed intervals require the stronger bound at both common endpoints. Each range may be split again. Each radial leaf needs a Slab, a subdivision of the full rotation interval into rows, each further subdivided in the ray angle. Leaf accepts exact or rounded nominal vectors if the rounding error is proved. BoxProof accepts either an exclusion or a signed cost bound. The theorem one_witness can reduce the lattice comparison to a single closest translate. See Examples.lean for two fully verified individual leaves.

These are proof objects with real inequalities as obligations. There is no automatic reader of the C++ tables. The Taylor and tangent grids in the companion numerical proof use different estimates and symmetry reductions. Constructing these interval proofs or proving CoreEstimate another way is the outstanding step. The upper bound using 39 points is outside this project.

## Source guide

| Modules | Subject |
|---|---|
| Geometry, Components, Counting, Price | Minimal failures, exceptional graph, signed inequalities and constants |
| Rays, Lattice, Cells, LocalGeometry | Kernel, packing, uncovered translations and measurability |
| Sector, Polar, Projection, Discrete, Sixfold, Unfold, Area | Polar area, lattice projection and the one-cell estimate |
| Enclosure, Reduction | Local enclosure inequalities and the reduction to pair estimates |
| ShortGeometry, RotateKernel, ShortPoint, Short, Bounded | Initial radial reduction and the earlier short-distance estimate |
| Retreat, Opposite, Paired | Section 3.1 and the reduction to CoreEstimate |
| Boxes, BoxSound, Tiles, Certificate | Uniform bounds on boxes, integration and coverage by interval trees |
| Nearest, Examples | A single nearest-copy witness and two certified sample boxes |
