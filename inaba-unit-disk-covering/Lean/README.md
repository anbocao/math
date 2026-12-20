# Covering up to thirteen points by disjoint unit disks

[Disk13.lean](Disk13.lean) proves that every finite set of at most thirteen points in the Euclidean plane admits a cover by unit disks. Each point lies strictly inside a disk, and distinct centers are strictly more than two units apart. The disks therefore remain disjoint when their boundaries are included.

```lean
theorem cover_at_most_thirteen (P : Finset ℂ) (hp : P.card ≤ 13) :
    ∃ C : Finset ℂ, C.card ≤ P.card ∧ (∀ x ∈ P, ∃ c ∈ C, dist x c < 1) ∧
      (∀ c ∈ C, ∀ d ∈ C, c ≠ d → 2 < dist c d)
```

The plane is identified with ℂ. The only hypothesis is the cardinality bound. [Disk13.disjoint_closed_disks](Disk13.lean) gives a second statement using Mathlib's `Metric.closedBall` and `PairwiseDisjoint`.

## Reproduce the proof

Use Lean 4.24.0 and Mathlib v4.24.0. The toolchain and Lake configuration pin these versions. From this directory on a machine with Elan, Git and a native build toolchain, run

```sh
lake update
lake exe cache get
LEAN_NUM_THREADS=8 lake build Disk13
```

To recheck the mathematical modules in dependency order in a fresh temporary directory, run `LEAN_NUM_THREADS=8 bash check.sh`. The script first builds the numerical results with Lake, which reuses unchanged artifacts. To force a new evaluation of the three Boolean checks, run `lake clean disk13` before rebuilding or start with a fresh checkout. Set the thread count to suit your machine.

Lake compiles [Disk13Calc.lean](Disk13Calc.lean) as a native module. Running the numerical proof file directly without this build step can be very slow. A local run of the three checks took about four minutes with eight Lean worker threads. The time for Mathlib setup and the geometric proofs is additional.

## What Lean checks

[Disk13.Fast.core_sound](Disk13/Complete.lean) proves that three successful Boolean checks imply the real-variable estimate on the whole interval from 0.006 to 48. Its axiom list contains only `propext`, `Classical.choice` and `Quot.sound`.

[Disk13Results.lean](Disk13Results.lean) proves those three equalities by `native_decide`. The final theorems consequently also depend on `Lean.ofReduceBool` and `Lean.trustCompiler`. This requires trusting the native compiler and runtime. The proof has no project-specific axioms, proof placeholders or external numerical inputs. The C++ checks in the paper are separate.

[check.txt](check.txt) records the theorem types and the output of `#print axioms`. In particular, `Disk13.core_estimate` has type `Disk13.CoreEstimate` with no premises. The earlier theorem `thirteen_from_core` is now applied to this proof.

| Result | Closed interval or intervals for the distance | Upper bound on the average |
| --- | --- | --- |
| `tiny_checked` | [0.006, 0.02] | 0.0024 |
| `ordinary_checked` | [0.02, 1.94] and [2.06, 48] | 0.0024 |
| `window_checked` | [1.94, 2.06] | 0.0034 |

The bounds hold between grid points and include both endpoints of each interval. At 1.94 and 2.06 the stronger bound also holds. For positive distances up to 0.006 the analytic theorem [paired_average](Disk13/Paired.lean) gives an upper bound of −0.00048.

## Reading the argument

1. [Area](Disk13/Area.lean), [Reduction](Disk13/Reduction.lean) and [Paired](Disk13/Paired.lean) reduce the covering problem to bounds on an averaged signed contribution for each pair of points.
2. [Sym](Disk13/Sym.lean) reduces the outer angular integral to a twelfth of a turn. [Trig](Disk13/Trig.lean) proves the error bound for integer Taylor approximations to directions. [PriceBin](Disk13/PriceBin.lean) bounds the price and cap throughout each angular interval.
3. [PackProof](Disk13/PackProof.lean), [Inner](Disk13/Inner.lean), [Sweep](Disk13/Sweep.lean) and [RayProof](Disk13/RayProof.lean) control all lattice copies. [GridBound](Disk13/GridBound.lean) integrates the signed upper bounds. A coarse angular interval can be skipped only when a proof excludes the entire interval.
4. [OuterError](Disk13/OuterError.lean) and [OuterProof](Disk13/OuterProof.lean) control the change of radius and rotation throughout each cell. [TabProof](Disk13/TabProof.lean) covers the triangular lookup table with its rounding errors. [LocalProof](Disk13/LocalProof.lean) handles adaptive subdivision near zero and two.
5. [Complete](Disk13/Complete.lean) joins the three checks. [FiniteCover](Disk13/FiniteCover.lean) pads smaller sets to thirteen points, dilates the centers slightly while preserving strict coverage, and discards unused centers.

The [earlier interval certificate](Disk13/Certificate.lean) and its [examples](Disk13/Examples.lean) remain available as an alternative sufficient condition. The complete proof uses the integer checker above. The 39-point obstruction and the results for special configurations of fourteen points remain outside this formalization.
