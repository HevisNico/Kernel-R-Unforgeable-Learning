# The middle product bit with adaptive read-once queries

These two research drafts study bit $n-1$ of $xy$ for unsigned $n$-bit words.
A deterministic free binary decision diagram (FBDD) can choose its next bit
after every answer. No directed path can read a bit twice. An ordered binary
decision diagram (OBDD) follows a single order. Size counts internal nodes.
All error probabilities below use independent uniform words.

**The exact exponent for unrestricted FBDDs remains open.** The proposed
proofs need independent review. The Lean results in
[PR #110](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/110)
apply to the earlier fixed-order result. There is no Lean verification of
these extensions.

## Read the results

[Adaptive schedules for the middle product bit](six-fifths.pdf) · [TeX](six-fifths.tex)

| Setting | Proposed bound | Where to check |
| --- | --- | --- |
| Exact, choose either word after every answer, each word low to high | $\Theta(2^{6n/5})$ even with boundedly many pending lower bits | Sections 1–3, self-contained |
| Exact, any adaptive interleaving of $r$ arbitrary fixed lists | $\log_2 S\ge 6n/5-O(r\log(1+2n/r))$ | Sections 4–7, uses estimates in the [fixed-order paper](../middle-bit-obdd-six-fifths/main.pdf) |
| Both words low to high, error $2^{-\alpha n}$ for fixed $\alpha>0$ | Exponential rate $1+\min(\alpha/2,1/5)$ | Sections 8–9, using Sections 1–3 |

The exact rate stays at $6/5$ for $r=o(n)$, minimizing over the lists.
Theorem 3 gives a necessary condition on any exact FBDD that beats this
rate. Under the input restriction in Section 4, every particular read set
at the first critical cut must then have exponentially small probability.
The proof estimates exceptions for a fixed set before intersecting with
the event of reaching it.

[The middle product bit with adaptive read-once queries](main.pdf) · [TeX](main.tex)

For **unrestricted** FBDDs at error $2^{-\alpha n}$, the proposed proof
gives $\log_2 S=2\alpha n+O_\alpha(\log n)$ for fixed $0<\alpha\le4/11$,
matching an ordered construction. A small margin past $4/11$ gives
$\Omega(2^{8n/11})$ for exact FBDDs. The best upper bound used here is
$O(2^{6n/5})$ from the ascending ordered construction.

Sections 14–18 replace the earlier schedule of fixed depths by one
stopping rule. At each depth, estimate the number of compatible prefixes
using only the two end intervals. Stop as soon as the estimate is small
enough. The previous query gives a lower bound at this same depth, even
if it joined several pieces of a read set. The proof uses that lower
bound to exclude any remaining obstruction from internal runs.

The count itself also improves. List the positions of an interval union
of size $e$ cyclically. If $a$ of those positions have been read, a
window of $r$ consecutive entries contains at least $ra/e$ of them. At
precision $r$ one can count changes on that window at polynomial cost.
For $0<r\le e$ this reduces the one-word exponent from $e(e-r)/(2e-a)$
in the [previous proof](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/681e5db264be2aa67f25dc218e715204eb9dbec3/papers/middle-bit-fbdd/main.pdf)
to $a(e-r)/e$.

Section 20 separately examines a possible extension to $3/4$. Two
parameter choices satisfy a relaxed system at that rate. An additional
Fourier estimate rules out the first choice at the stated lengths.
The second survives this test. Neither point establishes that such a path
exists in an FBDD.

For example, at error $2^{-n/4}$, reading each word low to high forces
rate $9/8$ even with adaptive choice of the next word. An OBDD that reads
the second word high to low achieves rate $1/2$. This separation uses
only Sections 1–3 and 8–9 of the first draft and the construction in
Section 19 of the second.

## Reproduce

From this directory use Python 3.10+ and a full TeX Live installation.

```sh
python3 -I -S certificate.py
python3 -I -S cosine.py
python3 -I -S checks.py
python3 -I -S check_frontiers.py
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error six-fifths.tex
pdflatex -no-shell-escape -halt-on-error six-fifths.tex
```

All four Python checks use only the standard library. The recorded
output in [verified.txt](verified.txt) was obtained with Python 3.12.
Keep assertions enabled.

- [check_frontiers.py](check_frontiers.py) tests the low-prefix formulas,
  equal rows and signed changes for word lengths 5–11, the cut transitions
  for length 10, near-equal rows for lengths 5–10, and the rounded ascending
  scan for lengths 2–8. Testing precisions include deliberately coarse
  settings to check the error criterion.
- [certificate.py](certificate.py) verifies the 21 finite cut systems in
  Sections 15–18 of the unrestricted draft against [cuts.json](cuts.json)
  using rational arithmetic and directed rounding of logarithms. It also checks
  the two independent numerical examples in Section 20.
- [cosine.py](cosine.py) verifies both contraction inequalities on 2,048
  cells each. Positive trial vectors are generated locally. Only the exact
  componentwise inequalities are needed.
- [checks.py](checks.py) checks small cases of the match count, character
  cancellation, individual Walsh coefficients, tree projection, cyclic
  windows, monotonicity of the stopping estimate and the reflected scan.
  It maximizes over adaptive queries by solving both subtrees separately.

## Reading the certificate

Each key in [cuts.json](cuts.json) identifies one case from Section 18.
All counts are normalized by $K$. Coordinate `z` represents the depth $h/K$
throughout the full interval $[2/3,1]$.

| Keys | Cases | Meaning |
| --- | ---: | --- |
| `both.0.1` and variants | 4 | Both end counts are at least the threshold. The two flags select an internal run in A and the side of the split at $i+j=r$. |
| `short.A.2` and variants | 15 | The shorter end has length at most $r$. Choose an internal run in A or B, or the terminal depth, and one of five intervals for $(i-r)/i$. |
| `long.B` and `long.terminal` | 2 | Both ends have length at least $r$. Symmetry lets us use B when an internal run is needed. |

All ratio intervals are closed and numbered from zero. Each entry lists
pairs [zero-based inequality index, positive multiplier]. The order of
the inequalities is defined in `systems()`. A strictly negative upper
bound on the weighted sum over the full unit box excludes the case.

To rediscover a certificate in a separate working copy, issue
`python3 certificate.py --generate` with NumPy and SciPy installed. This
rewrites `cuts.json` in that copy. Different valid multipliers can result.
The numerical solver only proposes weights. The exact verifier checks them.

## Review priorities for the unrestricted draft

1. Check the transition from a common continuation to agreement on almost
   every full suffix, and from there to the affine lift in Sections 5–7.
2. Check Sections 8–11, especially freezing bits that were never queried,
   the tree projection and the density change for the actual shift.
3. Check the order of the dyadic digits in Sections 12–13 and the
   simultaneous interval estimate used for the selected window in Section 14.
4. Check the monotonicity of the guaranteed precision and the end count in
   Section 15. Match Sections 16–18 to `systems()`. The certificate proves
   the finite implications. The passage from arbitrary branching programs
   to those implications needs independent review.
5. The ordered upper bound in Section 19 and the extra test in Section 20
   can be checked separately.
