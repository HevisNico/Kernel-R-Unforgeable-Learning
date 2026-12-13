# Kernel R · Who chooses the first useful bit?

*Proposed arguments for review · 13 December 2026 · Discrete M2*

[Read the proof](NOTE.md) · [Twelve-page paper](first-bit.pdf) · [Finite checks](run_checks.py) · [Recorded results](results.txt)

[Counting the first gains](../partial.md) leaves a selector free to name any reading outside a public list. Could it always choose a convenient auxiliary bit? Here two calculations share a pair of origins modulo three. On either side, every Boolean coordinate, including every slack, tests one residue of the other calculation. The selector sees the public input, both old histories and all rules. Its address can change on each call.

## Which success criterion?

For one fixed witness, a fixed origin indicator with predicted value zero is correct on exactly two thirds of uniform challenge pairs. With witnesses 00 and 11, accepting any compatible repair separately on each challenge raises this very same score to 26/27. Giving each coordinate its own verifier raises it to 242/243. Neither high score requires learning a witness.

| Quantifiers | Claim in the note |
| --- | --- |
| Every uniquely satisfiable formula, averaging over its public challenges and the selector’s coins | An inverse-polynomial advantage over 2/3 for a single randomized polynomial-time selector is equivalent to NP = RP. The decoder uses how often a particular address and value occur, including the calls that select a different address. |
| A separate explicit distribution of easy calculations | A polynomial-size constant-depth circuit with AND, OR, NOT and one fixed prime modulus cannot beat 2/3 by a fixed positive constant for arbitrarily large sizes. A MOD 6 circuit recovers the answer exactly. |
| Every pair of unique verifiers, with a constant advantage | In the stated nonuniform circuit classes, such a selector yields circuits for SAT. The argument uses advice. |

The full deterministic exact problem in the [preceding note](../partial.md) is equivalent to P = NP. The restricted lower bound here leaves this question open. No chronological restriction is placed on algorithms that process public data.

[Who chooses the witness?](../witness/README.md) follows up with a storage bound and deterministic list recovery on a different public grid.

## Reproduction

From this directory use Python 3.12 or 3.13 with the standard library and assertions enabled.

```sh
python3 -B run_checks.py > actual.txt
diff -u results.txt actual.txt
```

- `frames.py` constructs systems of signed exact-one constraints with two rotating origins. Its small-instance model enumerator is exponential in general.
- `check_frames.py` exhausts the gate tables, includes free and inconsistent variants and checks the dependency of each variable on the other calculation.
- `check_challenges.py` tests all 729 pairs of length-three challenges against a two-bit unique witness.
- `spectrum.py` implements the prefix energy search. The callback `select` is the hypothesized predictor. The code supplies no general predictor for SAT.
- `check_spectrum.py` checks the baseline and a moving-address control that deliberately receives the answer on a third of its calls. Recovery in that control uses exhaustive small-dimensional energy calculations. The separate plane example checks the sampled algorithm at threshold 0.30 with a fixed seed. The proof uses fresh, independent random bits.
- `check_ambiguity.py` enumerates solutions for two alternative encodings with witnesses 00 and 11. It tests a constant answer against the existence of a compatible repair for each public challenge.
- `check_moduli.py` checks the MOD 6 shortcut and the translations used in the circuit argument.
- `check_m2.py` uses the [parent compiler](../history_windows.py), [raw cover search](../check_windows.py) and [labels](../partial.py). It checks 32 reference histories, 110,064 first gains on 16 boards and every gain on four further challenge boards.

The sampled plane test and the exhaustive prefix search serve different purposes. Neither supplies a predictor for SAT. The finite checks do not prove the asymptotic claims. The arguments have not been independently reviewed or formalized in Lean.
