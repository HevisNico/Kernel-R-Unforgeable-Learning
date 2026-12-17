# The middle product bit with adaptive read-once queries

These three research drafts study bit $n-1$ of $xy$ for unsigned $n$-bit words.
A deterministic free binary decision diagram (FBDD) can choose its next bit
after every answer. No directed path can read a bit twice. An ordered binary
decision diagram (OBDD) follows a single order. Size counts internal nodes.
All error probabilities below use independent uniform words.

**The exact exponent for unrestricted FBDDs remains open.** The proposed
proofs need independent review. The Lean results in
[PR #110](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/110)
apply to the earlier fixed-order result. There is no Lean verification of
these extensions.

## Latest results

[Two cuts for the middle product bit](delayed.pdf) · [TeX](delayed.tex)

| Setting | Proposed bound | Where to check |
| --- | --- | --- |
| Exact, unrestricted FBDD | $\Omega(2^{28n/37})$, improving $\Omega(2^{3n/4})$ | Sections 4–9, using the size versus error paper below |
| Uniform error at most $2^{-\alpha n}$, fixed $0<\alpha\le .37839$ | $\log_2 S=2\alpha n+O_\alpha(\log n)$, matching an ordered construction | Same proof, with the upper bound in Section 28 of the earlier paper |
| Exact, a constant fraction of odd pairs have only short runs at the cut in Section 1 | $\Omega(2^{6n/5})$ | Sections 1–3, independent of both cut certificates |

A run is a consecutive interval of bit positions already read in one word.
In the last row each run has length at most $\lfloor n/32\rfloor$ at the
specified cut. Queries need not be consecutive in time. Section 4 gives a
schedule with $2^{n/5}$ equiprobable read sets at that cut. The proof pays
no factor for the number of sets.

More generally, let $d$ count the lower hidden positions in Section 1.
For each such position, the program has read that bit and a whole window
of $\lfloor n/32\rfloor+1$ opposite bits. If $S\le 2^{\lfloor6n/5\rfloor-s}$,
then $d\ge s-t$ on all but $O(2^{-t})+2^{-\Omega(n)}$ of independent
uniform odd pairs for $0\le t\le s$. This is a necessary condition on
any program saving nodes. The ordered upper bound remains $O(2^{6n/5})$.

The unrestricted improvement uses a different cut. It delays a stop
when a long internal run reaches into the opposite end. The contact
persists under further queries as long as the ends stay disjoint.
Keeping the contribution of missing matches to the number of adjacent
pairs improves one Fourier bound. The new note calls the size versus
error paper A and the schedules paper B.

## Earlier results used in the proofs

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

For **unrestricted** FBDDs this earlier draft gives the exact lower bound
$\Omega(2^{3n/4})$, up from
[$\Omega(2^{8n/11})$](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/3c867967286aea89e88c8fde823114483aafec9d/papers/middle-bit-fbdd/main.pdf).
The ascending ordered construction still gives $O(2^{6n/5})$.
For uniform error $2^{-\alpha n}$ and fixed $0<\alpha\le20000/53331$,
the proposed proof gives $\log_2 S=2\alpha n+O_\alpha(\log n)$, matching
an ordered construction. The small margin past $3/8$ absorbs the
polynomial loss in the exact lower bound.

## How the earlier unrestricted proof works

At a node, group the retained prefixes by a bounded number of label bits.
Within a group, small error and a common continuation force nearly equal
products on a common suffix and its single-bit flips.
Sections 1–7 establish the first precision guarantee. Sections 8–13
improve it by varying one word at a time. A decision tree projection
accounts for the adaptive choice of the next digit.

- **Counting possible prefixes.** Sections 14–15 use a dense cyclic
  window or a single interval to specify fewer hidden digits. When
  only one word has internal changes, multiplication by a power of two
  removes both high ends from the comparison. The internal changes can
  then have only polynomially many values under the stated length condition.
- **Using neighbors.** Sections 16–19 gain precision for adjacent
  matches of free digits. Hölder's inequality combines that gain with
  cosine factors from the read interval and both ends. The estimate
  averages over any extra frozen digits before selecting the intervals.
- **Varying both words.** Sections 20–21 vary high digits of one word
  together with digits of the other far enough up to make all cross terms
  vanish modulo $2^n$. The two groups have separate query budgets. The
  shift used in the second moment stays uniform at valuations zero and one.
- **Stopping.** Sections 22–27 stop at the first depth where the ends
  alone give a small enough count. The preceding query also gives a
  lower bound there. Any internal run invalidating the count would have
  to satisfy one of 40 incompatible systems of inequalities.

For example, at error $2^{-n/4}$, reading each word low to high forces
rate $9/8$ even with adaptive choice of the next word. An OBDD that reads
the second word high to low achieves rate $1/2$. This separation uses
only Sections 1–3 and 8–9 of the first draft and the construction in
Section 28 of the second.

## Reproduce

From this directory use Python 3.10+ and a full TeX Live installation.

```sh
python3 -I -S certificate.py
python3 -I -S cosine.py
python3 -I -S checks.py
python3 -I -S check_frontiers.py
python3 -I -S delayed.py
python3 -I -S check_delayed.py
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error six-fifths.tex
pdflatex -no-shell-escape -halt-on-error six-fifths.tex
pdflatex -no-shell-escape -halt-on-error delayed.tex
pdflatex -no-shell-escape -halt-on-error delayed.tex
```

All six Python checks use only the standard library. The recorded
output in [verified.txt](verified.txt) was obtained with Python 3.12.
Keep assertions enabled.

- [delayed.py](delayed.py) uses the linear forms in certificate.py
  and the transfer checks in cosine.py. It verifies all 77 systems in
  [delayed.json](delayed.json) using 686 positive integer multipliers.
  It also checks the three additional cosine estimates and the numerical
  margin in Section 2. Use `python3 delayed.py --generate` with NumPy and
  SciPy in a separate copy to rediscover the multipliers.
- [check_delayed.py](check_delayed.py) tests both cuts on words of lengths
  2–7, including every positive precision, contact conditions for the same
  run and all single-query extensions with disjoint ends and nonincreasing
  precision. It checks 3,710,966 such transitions.
- [check_frontiers.py](check_frontiers.py) tests the low-prefix formulas,
  equal rows and signed changes for word lengths 5–11, the cut transitions
  for length 10, near-equal rows for lengths 5–10, and the rounded ascending
  scan for lengths 2–8. Testing precisions include deliberately coarse
  settings to check the error criterion.
- [certificate.py](certificate.py) verifies the 40 cut systems in Sections
  23–27 against [cuts.json](cuts.json). It checks 361 positive integer
  multipliers using rational arithmetic and directed rounding of logarithms.
- [cosine.py](cosine.py) verifies seven operator inequalities on 8,192
  cells each. Six use a positive trial vector. The seventh bounds the
  ratio of the two-step to the one-step moment for adjacent matches.
- [checks.py](checks.py) checks small cases of the match count, character
  cancellation, individual Walsh coefficients, tree projection, cyclic
  windows, monotonicity of the stopping estimate and the reflected scan.
  It also checks shifted adjacencies, both shift laws and the exact formula for
  each two-group Walsh second moment before the valuation restriction,
  and the upper bound after restriction. Section 29 gives the ranges and counts.

## Reading the delayed cut certificate

Section 9 of the new note lists the 32, 42 and 3 systems in the three
families. The first two flags of a `both` key choose the internal run
in A and the split at $i+j=r$. The next field distinguishes the two
ways a delay reaches its threshold (`wait` and `limit`) from the four
cases for a stop under the earlier rule (`below`, `small`, `low`, `past`).
The other families use the six ratio intervals and the orientation of
the internal run described in Sections 7–9. As in the preceding paper,
`hit` adds a necessary joint test when the overlap is positive and
`zero` imposes zero overlap. All coordinates are scaled by $K$.

## Reading the earlier certificate

Each key in [cuts.json](cuts.json) identifies one case from Section 26.
All counts are normalized by $K$. Coordinate `z` represents the depth $h/K$
throughout $[2/3,1]$. Coordinate `a` is the overlap $s/K$ from Section 25,
measured after exchanging the two words in the internal A case.

| Example keys | Cases | Meaning |
| --- | ---: | --- |
| `both.0.0.right.hit`, `both.1.1.free.zero` | 12 | Both end counts are at least the threshold. The flags select an internal run in A and the side of the split at $i+j=r$. With no internal A run, the grid estimate gives two cases. |
| `short.A.2.hit`, `short.terminal.2` | 25 | The shorter end has length at most $r$. Choose an internal run in A or B, or the terminal depth, and one of five intervals for $(i-r)/i$. |
| `long.B.zero`, `long.terminal` | 3 | Both ends have length at least $r$. Symmetry lets us use B when an internal run is needed. |

In every nonterminal case, `zero` imposes $s=0$. The `hit` branch adds
the joint test forced by $s>0$ and relaxes that strict inequality to
$s\ge0$. Both branches include the combined test from Section 16.

All ratio intervals are closed and numbered from zero. Each entry lists
pairs [zero-based inequality index, positive multiplier]. The order of
the inequalities is defined in `systems()`. A strictly negative upper
bound on the weighted sum over the full unit box excludes the case.

To rediscover a certificate in a separate working copy, issue
`python3 certificate.py --generate` with NumPy and SciPy installed. This
rewrites `cuts.json` in that copy. Different valid multipliers can result.
The numerical solver only proposes weights. The exact verifier checks them.

## Review priorities

For the new note, check the selection among four cores and the use of
odd references in Sections 2–3. In Section 5 check the terms for both
types of missing match. In Sections 6–9 check that an active delay
persists, that the two crossing alternatives cover all cases and that
the inequalities in `systems()` are necessary. The numerical certificate
does not establish these analytical and combinatorial implications.

The following points concern the earlier size versus error draft.

1. Check the transition from a common continuation to agreement on almost
   every full suffix, and from there to the affine lift in Sections 5–7.
2. Check Sections 8–11, especially freezing bits that were never queried,
   the tree projection and the density change for the actual shift.
3. Check the order of the dyadic digits in Sections 12–13 and the
   simultaneous interval estimate used for the selected window in Section 14.
4. In Sections 16–19, check the adjacency gain and the order of
   conditioning in the weighted Hölder estimates. In Sections 20–21,
   check the two low bits of the multiplier, the uniform shift and the
   transfer of a bad prefix to ordinary leaf mass.
5. Check monotonicity in Section 22 and match Sections 23–27 to
   `systems()`. The certificate proves the finite implications. The
   translation from arbitrary programs to those implications needs
   independent review.
6. The matching ordered upper bound in Section 28 can be checked separately.
