# Finite checks for Small circuits and costly rejections

**Kernel R · 31 December 2026**

Python 3.10 or later and its standard library suffice. Use a POSIX shell and `diff` to compare the outputs. Run in `papers/all-words` or in the extracted `all-words-tests` directory.

~~~sh
sh verify.sh
~~~

This runs the nine programs in the order below and compares their combined output with `checks.txt`. Each can also be run with `python3 -B`. Keep the programs together for the local imports. No network access is needed.

## Small circuits and costly rejections

| Program | Pages | Finite checks |
| --- | --- | --- |
| [constants.py](constants.py) | 4–7 | Enumerate the order-three blocks and the joins with one or three outlets. Examine 254 proper nonempty supports of differences between two hypothetical fillings. Test all connector targets. |
| [host.py](host.py) | 6, 8, 14 | Build the physical triples for four mesh sizes. Check simplicity, degrees, the five uncovered ports, the single failing line at a reference assignment, the weight of the path words and the group program identities. The three permutations are test wirings. |
| [planar.py](planar.py) | 7 | Compare splicing with direct evaluation on 134 small residuals. Include rotations, constants, shifted inverse pairs and missing edges. Check the full value sets of 24 nested or disjoint words. |
| [spheres.py](spheres.py) | 10–13 | Check factorizations for all 59 nonidentity targets at each prime. Use the same source symbols on two triangulated cubes with independent changes of frame. Verify 1,200 paired lifts including 720 cases with one source defect. |
| [tails.py](tails.py) | 18–19 | Independently enumerate 35,312 words in the local formats and 3,103 packing unions for a charged four-cycle over the cyclic group of order three. Check the two inequalities pointwise for all five cutoffs and verify the replacement count and recovery of the original word. Include multiple impossible components and incompatible fixed lines. |
| [cores.py](cores.py) | 15, 18–20 | On an octahedron and two covers, sum the rooted sampling probabilities with exact fractions and verify both bounds on the sums over connected sets for every cutoff. On an $A_5$ system with four free variables all 60 displays pass every three-variable test. Only one extends. |

## What every membership circuit must do

| Program | Pages | Finite checks |
| --- | --- | --- |
| [fanout.py](fanout.py) | 3–5 | Check the 10,800 completion bijections, the four-cell choices, signed gate identities, 5,196 graph topologies and simultaneous simplification in 40 circuits. |
| [layers.py](layers.py) | 6–7 | Check 49,565 integer scores, including scores between consecutive lesson levels. Test recovery of all input complements on 2,046 inputs to small adjacent sorting networks. |
| [traces.py](traces.py) | 8–14 | Check cuts of a small ring, replacements conditioned on other rows, disjoint subcube families on three coordinates, and formal proof patterns for equality. The rings here have zero charges, unlike the example in `tails.py`. |

The cyclic examples use two variables per line and two lines per variable. They test combinatorial steps. The mesh checks use fixed seeds where sampling is involved. No program computes the asymptotic minimum cost in (1), verifies an expander family or searches for optimal general circuits.

## Rebuilding the test archive

~~~sh
python3 -B bundle.py
~~~

The output is `verification.zip`, with a SHA-256 manifest. The two licenses come from the repository root or the extracted copy. Rebuilding in the extracted directory with unchanged LF line endings should give the same bytes. Only the finite checks and supporting files are bundled.

## Building the manuscripts in the repository

~~~sh
sh build.sh
~~~

This runs pdfLaTeX twice per manuscript with shell escape disabled. It uses standard TeX Live packages including Palatino and Helvetica support, TikZ, microtype and bookmark. The script checks the final logs for warnings, overfull boxes and missing characters.
