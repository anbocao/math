# Covering points with disjoint unit disks

[Paper (PDF)](Unit-disks.pdf) · [LaTeX source](Unit-disks.tex) · [Verification code](proof/) · [Lean 4](Lean/)

Given finitely many points in the plane, can a packing of unit disks cover all of them? Centers must be at least two units apart. There is no prescribed lattice or limit on the number of disks.

Let $\sigma$ count how many arbitrary points can always be covered using open disks, and let $N$ denote the corresponding number when boundary points count. The draft argues that

$$13 \leq \sigma \leq N \leq 38.$$

| Result | Method | Evidence |
| --- | --- | --- |
| Every 13 points admit an open cover | Rotation averaging, a graph bound, and interval estimates | [Two numerical checks](proof/README.md#lower-bound) and [partial Lean proof](Lean/README.md) |
| A particular 39-point set has no closed cover | Subdivision of possible center positions and two partition searches | [Rational coordinates](proof/points39.txt) and [verification programs](proof/README.md#upper-bound) |
| Deleting any one point from that set allows a strict cover | Explicit rational center coordinates | [39 witnesses](proof/remove39.txt) |

The 39-point set is minimal under deletion. A different set with fewer points could still obstruct coverage. The question for 14 arbitrary points remains open in this work.

## Fourteen points

A separate [research supplement](fourteen-points/) gives two sufficient conditions for fourteen points. The tests cover all configurations with minimum separation at least 0.38, as well as all configurations with at most nine pairs at distances in [1.990, 2.026]. The general lower bound remains 13 in this work.

## Reproduce the results

From this directory, with Python 3.9 or later and a C++17 compiler supporting signed 128-bit integers, run

```sh
cd proof
python3 verify.py --full
```

The [recorded run](proof/full-run.txt) shows all requested checks passing. See the [build instructions](proof/README.md) for the faster check and the option to disable OpenMP. Compile the self-contained manuscript twice with pdfLaTeX.

## Formal verification status

Lean proves the area estimate and the short-distance bound $A(r) \leq -0.00048$ for $0 < r \leq 0.006$. The 13-point theorem still takes an explicit hypothesis for $0.006 \leq r \leq 48$. The C++ programs use different enclosures from the Lean certificate. The 39-point computation is outside Lean. See [the theorem signatures](Lean/check.txt) and Appendix B of the paper.

## Background and review

The argument builds on [Aloupis et al.](https://2012.cccg.ca/papers/paper13.pdf), [Bundo and Nakai](https://arxiv.org/abs/2612.13642) and [Perrault](https://arxiv.org/abs/2612.16399). The paper documents the use of ChatGPT in the search, proof development, code and writing. Independent review is pending. Corrections and reproducible counterexamples are welcome.
