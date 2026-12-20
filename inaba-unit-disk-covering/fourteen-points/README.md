# What works for fourteen points?

[Read the supplement](Fourteen-points.pdf) · [LaTeX](Fourteen-points.tex) · [Main paper](../Unit-disks.pdf)

These are two **sufficient conditions** for a cover by disjoint open unit disks. Each uses a computer-assisted argument. Neither is formalized in Lean.

| Sufficient condition on 14 points | Main idea | Code | Recorded run |
| --- | --- | --- | --- |
| Every pair is at least 0.38 apart | Use disjoint rotation intervals to count negative contributions at full weight | [separated.cpp](separated.cpp) | [Output](separated-run.txt) |
| At most nine unordered pairs have distance in [1.990, 2.026] | Use a signed estimate with weight 1/13 and count exceptional pairs | [nine.cpp](nine.cpp) | [Output](nine-run.txt) |

A counterexample would need both a pair closer than 0.38 and at least ten pairs in that narrow band. These conditions help focus the search. They also allow easy covers. For example, place seven points on each of the two lines $x=0$ and $x=2$, at heights $k/100$ for $k=-3,\ldots,3$. The minimum distance is $0.01$ and all 49 cross-pairs lie in the narrow band. Two open unit disks centered at $(0,0)$ and $(2,0)$ cover the set.

## Reproduce

Run these commands from this directory with GNU C++ supporting signed 128-bit integers and Python 3.9 or later.

```sh
g++ -std=c++17 -O3 -fopenmp separated.cpp -o separated
OMP_NUM_THREADS=6 ./separated > separated-local.txt
python3 check.py separated-local.txt

g++ -std=c++17 -O3 -fopenmp nine.cpp -o nine
OMP_NUM_THREADS=6 ./nine > nine-local.txt
python3 check-nine.py nine-local.txt
```

Keep assertions enabled. To run serially, omit the OpenMP option. The Python programs check the constants, summaries and local intervals. The interval enclosures themselves are computed by the C++ programs. Parallel runs may reorder the interval lines. The two tests share code and mathematical assumptions. Independent review is pending.

## What remains to try

For close neighbors, the rotation intervals used in (A) can overlap. One possible extension is to split the negative weight among eligible neighbors on the overlap and compare the loss against the savings from short distances. The proof would need a bound valid for all possible clusters and angles.

For the upper bound, the [39 deletion witnesses](../proof/remove39.txt) rule out a direct deletion from the known example. A smaller obstruction would need changed coordinates or a new configuration. A candidate can be tested with the center subdivision in the [main verification code](../proof/).
