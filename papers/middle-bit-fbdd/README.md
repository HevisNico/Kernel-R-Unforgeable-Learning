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
gives $\log_2 S=2\alpha n+O_\alpha(\log n)$ for fixed $0<\alpha\le7/20$,
matching an ordered construction. A small margin past $7/20$ gives
$\Omega(2^{7n/10})$ for exact FBDDs. The best upper bound used here is
$O(2^{6n/5})$ from the ascending ordered construction.

The general proof uses two estimates that apply simultaneously across
adaptive read sets. A product of clipped cosine factors controls discrepancies
even when the program chooses which factors to omit. A nonnegative polynomial
on the unread bits bounds how many candidate prefixes can agree at a fixed
suffix. For an interval union of length $e$ containing $a$ read bits, at
precision $r\le e$ this replaces the exponent $e-r$ in a one-word count by
$e(e-r)/(2e-a)$. Sections 12–15 give these arguments. Sections 16–20
combine them at eight fixed depths and an additional path-dependent depth.

For example, at error $2^{-n/4}$, reading each word low to high forces
rate $9/8$ even with adaptive choice of the next word. An OBDD that reads
the second word high to low achieves rate $1/2$. This separation uses
only Sections 1–3 and 8–9 of the first draft and the construction in
Section 21 of the second.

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
- [certificate.py](certificate.py) verifies the 882 finite cut systems in
  Sections 16–20 of the unrestricted draft against [cuts.json](cuts.json)
  using rational arithmetic and directed rounding of logarithms.
- [cosine.py](cosine.py) verifies both contraction inequalities on 2,048
  cells each. Positive trial vectors are generated locally. Only the exact
  componentwise inequalities are needed.
- [checks.py](checks.py) checks small cases of the match count, character
  cancellation, individual Walsh coefficients, tree projection, weighted
  counts, growth of the two ends and the reflected scan. It maximizes over adaptive queries by solving both subtrees separately.

## Reading the certificate

A key such as `1.01.10.0.0.0.0` records the table row, internal-run indicators
for A and B, indicators e ≥ r and f ≥ r, incoming orientation, outgoing
alternative, tail split at e+f ≥ 2r and interval in the weighted count.
The last four fields are zero-based. Row 9 uses an extra coordinate to
cover all depths of the additional crossing at once. Equalities are included on both sides of each applicable split.
Each entry lists pairs [zero-based inequality index, positive multiplier].
The order of the inequalities is defined in `systems()`.

To rediscover a certificate in a separate working copy, issue
`python3 certificate.py --generate` with NumPy and SciPy installed. This
rewrites `cuts.json` in that copy. Different valid multipliers can result.
The numerical solver only proposes weights. The exact verifier checks them.

## Review priorities for the unrestricted draft

1. Check the transition from a common continuation to agreement on almost
   every full suffix, and from there to the affine lift in Sections 5–7.
2. Check Sections 8–11, especially freezing bits that were never queried,
   the tree projection and the density change for the actual shift.
3. Check Sections 12–15, especially the order of the dyadic digits and the
   change of density from a uniform shift to a shift at a reference product.
4. Match Sections 16–20 against `systems()` in `certificate.py`.
   The certificate proves the finite implications. It does not certify the
   translation from arbitrary branching programs to those implications.
5. The ordered upper bound in Section 21 can be checked independently.
