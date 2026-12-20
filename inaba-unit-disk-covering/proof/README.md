# Bounds for covering points with disjoint unit disks

This is a research draft for review. The proposed bounds are 13 and 38. The upper bound uses a 39-point obstruction. The computations have not had outside review.

## Run the proof checks

Extract all files into one directory. Use Python 3.9 or later and a C++17 compiler with signed 128-bit integer support. GNU C++ 14.2 was used for the recorded run. No Python packages are required.

    python3 verify.py --full

The full run builds the programs in a temporary directory. It took a few minutes on the test machine. A faster check runs the main lower-bound computation, the box-based upper-bound check, the constants and all the deletion witnesses.

    python3 verify.py

OpenMP only accelerates the lower bound. On machines without it, for example with Apple Clang, use the serial option.

    OPENMP=0 CXX=clang++ python3 verify.py --full

Set OMP_NUM_THREADS to change the default of six. The expected summary is in expected.txt. The order of individual interval lines from the parallel programs can vary. A timeout, compilation failure, process error, or unresolved case proves nothing. A successful full run ends with "All requested checks passed."

## Lower bound

Read Sections 2 through 5 of the draft before auditing the integer bounds. This revision fixes the reversed exclusion test and changes the subdivision. Both implementations share the geometric argument. They have different formulas for the angular bounds. The second program uses a tangent parameter and integer square roots. See Appendix A. Neither program has had outside review.

* constants.py verifies the rational bounds on pi and the square root of three, the final strict inequality and the correspondence of the direct checker's coordinates with the data.
* lower.cpp encloses the integrals on the intervals in the manuscript. Its angular variable inside Kernel is the direction in the Voronoi hexagon. The directions in full and local are rotations of the point configuration.
* tangent.cpp independently bounds the same signed integrals using the appendix. On interval lines it prints the inner sector count followed by the outer count. The two counts occur in the opposite order in lower.cpp.
* arc442.py reproduces the invalid exclusion from the original draft on a positive-length subarc. Its output describes the old grid. It checks the example with exact fractions.
* Lower-bound outputs are integers in units of 1e-8. In the ordinary blocks the columns give the block, the midpoint where the maximum upper bound occurs in units of 1e-6, the maximum bound and a cumulative failure count. Lines beginning with "interval" give endpoints in units of 1e-6, outer and inner arc counts, the integer neighborhood radius before the lattice spacing allowance, and the bound. The wrapper checks that every required special interval is present without gaps.
* The analytic argument in Section 3.1 now extends through 0.006, overlapping the numerical check from 0.001 through 0.006. The use of a finite cutoff of 48 relies on the connected-component argument. The three constants 0.0024, 0.0034 and 0.49238 are used in the final comparison, with at most 56 exceptional unordered pairs among 78.

## Upper bound

The first line of points39.txt is the denominator 800. Each later pair of integers is divided by 800. The points are in the same order as the table in Section 6.

* direct.cpp is the direct center-rectangle proof in Section 6. It embeds the point list. It does not read standard input. Initially the list of possible centers is empty. The proof keeps adding centers whenever this is forced, without limiting them to any prescribed shape or to three centers. The coordinate endpoints are scaled integers. Everything between those endpoints remains available to a real center.
* box_check.cpp builds a superset of all possible groups per disk by subdividing the center plane. circle_check.cpp gets a second superset from circle intersections using exact radical comparisons. Both read points39.txt from standard input. Both enumerate partitions with a nonempty group for each disk, discarding disks assigned no point. Every point strictly inside a disk is forced to belong to it. A point at a tangency can be assigned to either disk.
* remove39.txt has common denominator 1000000 on its first line. Each later row gives the one-based index of the omitted point and pairs of center numerators. The script deletions.py checks strict separation and strict coverage of all retained points using arbitrary-precision integers. These witnesses prove minimality under deletion only.

To run the direct proof separately, use

    g++ -std=c++17 -O3 direct.cpp -o direct
    ./direct

To run the faster check alone, use

    g++ -std=c++17 -O3 box_check.cpp -o box_check
    ./box_check < points39.txt

## Manuscript

The LaTeX file Unit-disks.tex in the parent directory contains the figure and references. Compile it twice with pdfLaTeX using a standard TeX Live distribution. The manuscript has no byline. It acknowledges the use of AI in the search, the proofs, the code and the draft. No public submission or independent peer review has taken place.
