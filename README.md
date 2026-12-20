# Math

Research notes, proofs, and reproducible computations.

## Discrete geometry

[Covering points with disjoint unit disks](inaba-unit-disk-covering/) investigates Inaba’s problem. How many points in the plane can always be covered by unit disks with disjoint interiors?

The [research draft](inaba-unit-disk-covering/Unit-disks.pdf) gives computer-assisted arguments for guaranteed coverage of 13 points and an obstruction with 39 points. The [Lean 4 proof](inaba-unit-disk-covering/Lean/) establishes the 13-point guarantee with no outstanding mathematical hypotheses. Its finite interval checks use Lean’s native compiler. The 39-point obstruction is verified separately by the [companion programs](inaba-unit-disk-covering/proof/).
