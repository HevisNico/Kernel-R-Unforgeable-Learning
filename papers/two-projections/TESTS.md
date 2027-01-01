# Finite checks for Two projections of the same memory test

**Kernel R · 31 December 2026**

Python 3.10 or later and its standard library suffice. Use a POSIX shell and `diff` to compare the outputs. Run in `papers/two-projections` or the extracted `two-projections-tests` directory.

~~~sh
sh verify.sh
~~~

The script runs the six programs below in order and compares their combined output with `checks.txt`. Each can also be run separately with `python3 -B`. The programs require no network access.

## What the tests check

| Program | Paper | Check |
| --- | --- | --- |
| [projections.py](projections.py) | §§3–5 | Build the 18-position blocks for $K_4$ and $K_{3,3}$. Check simplicity, the three chord classes, the contracted graphs, data positions and the thin order. Eliminate the shared symbols for both projections and both primes with the input coefficients still symbolic. |
| [charges.py](charges.py) | §5 | On a separate ten-vertex example enumerate all $2^{11}$ and $3^{11}$ assignments on the shared edges. Compare against all endpoint patterns. In the disconnected control the two components cannot cancel each other's charges. |
| [pins.py](pins.py) | §§7–8 | Check the group equality and shifted ties, two copy orders, three class sizes, the six substitutions per master bit and the change in physical port weight and distance. |
| [disks.py](disks.py) | §§6, 12–14 | Check the face formulas for every logical triple with the target set to the first element. Exercise all target and central defect pairs, split corners, local factor patterns, commutators and small-field contractions. Gauge trials use a fixed seed. |
| [width.py](width.py) | §§9–11 | Compare direct spans of violating cylinder indicators with two independent order calculations. The cases include both prime alphabets, two matching-characteristic triangle controls and two boundary examples beyond the graph hypotheses, an isolated vertex and parallel edges. |
| [guards.py](guards.py) | §15 | Test all orders of a four-cycle and all flags of a seven-node tree. Check telescoping and the assignment of nonzero terms to failed conditions, including inconsistent flags. |

The weight reported by `projections.py` is for a small endpoint encoding. The physical weight calculation is in `pins.py`. No single program builds the full regularized host. The scripts do not compute large minimum tensor costs or establish an asymptotic lower bound.

## Rebuilding the test archive

~~~sh
python3 -B bundle.py
~~~

The output is `verification.zip`. Rebuilding in the extracted directory should reproduce the same bytes with LF line endings. There is a SHA-256 manifest inside the archive. The two license files come from the repository root or the extracted copy. The archive contains the checks only.

## Compiling the paper in the repository

~~~sh
sh build.sh
~~~

The build runs pdfLaTeX twice with shell escape disabled. It uses standard TeX Live packages including Palatino and Helvetica support, TikZ, microtype and bookmark. The script checks the final log for warnings, overfull boxes and missing characters.
