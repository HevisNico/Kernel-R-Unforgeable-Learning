# Can one multiple work on every finite union?

**Kernel R · 27 December 2026 · Research note for independent review**

[Paper, 28 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

At the Fermat cubic, can the integer in the central class $5+r\xi$ be fixed before choosing any branches? [Theorem 1](paper.pdf#page=3) gives an affirmative answer on a new sequence of three-dimensional branches. Every infinite subsequence detects every nonzero power series on the twenty-dimensional comparison. The branches meet pairwise only at zero.

## Which choices are uniform?

| Object | What can be fixed |
| --- | --- |
| Positive integer $r$ | One value for the whole sequence |
| Integral classes on the product families | Compatible on all finite unions, including any full jet at the centre |
| Rank and determinant | Five and trivial on each of these bases |
| Bundle up to isomorphism | One bundle works on all members of each **finite** list. The representative can change with the list. |

The [earlier construction](../five-branches/paper.pdf#page=20) used four-planes with a multiple allowed to depend on the list. Here each three-plane sits in two four-planes. This change is essential to the proof.

## Where the factors enter

- [Pages 4–8](paper.pdf#page=4) choose a test vector and two reflections. The second reflection avoids all the variable prime divisors from the first. The intersection contains the vector and two more directions.
- [Pages 9–13](paper.pdf#page=9) compute the mixed coefficient of the endomorphism bundle and lift its algebra over the completed period comparison. The obstruction calculation uses all 21 unpolarised directions.
- [Pages 14–17](paper.pdf#page=14) compose the kernels and take a Bézout combination on the same base. Injectivity of the second Bloch map controls central torsion.
- [Pages 18–23](paper.pdf#page=18) use the operations at two and three to match one integral class to every branch. Choosing the paths once gives compatibility for every finite sublist. Rank reduction is performed separately.
- [Pages 24–25](paper.pdf#page=24) reduce the return of a bundle to nine generating sections after a fixed twist on infinitely many individual branches. The sections must extend on the branch. This boundedness remains open.

## Why a new choice of bundle matters

[Theorem 8](paper.pdf#page=26) computes a sharp cost for the ordered rank reduction. Start at rank eight. In order of increasing exponent, add copies of $L^{-i}$ or divide by subbundles made of those copies, with $L=\mathcal O(kH)$. Keep every intermediate rank at least four and finish with the initial class minus three trivial summands. Global generation of the resulting rank-five bundle after twisting by $nH$ forces $n\ge21k$.

The [three quotients](paper.pdf#page=23) attain equality when the starting bundle twisted by $kH$ is generated. Thus even for the compatible classes in Theorem 1 we can choose representatives on growing finite prefixes with strictly increasing least generating twists. The proof does not rule out a different choice with a bounded twist.

## Reproduction

Run in this directory with Python 3.10+ and TeX Live.

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

```python
from check import costs, degree_count, generation_bound, reduction

assert (degree_count(1), degree_count(2)) == (20, 210)
assert costs(2) == (4 * 12 * 28)**2
assert costs(3) == (18 * 72 * 234)**2
assert generation_bound() == (240, 5130, 150, 3330)
assert reduction() == (-3, 0, 0, 0, 0)
```

The checks include all nonzero input vectors and all levels of two quaternary forms at each of three small primes. These test the finite-field assertion in isolation, including at seven. The proof puts seven among the fixed primes. The interpolation checks use sample lists. The program does not verify deformation theory, the integral descent or the return of one representative.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
