# Can a rhythm reproduce its own grouping?

[Paper, 13 pages](paper.pdf) · [LaTeX](paper.tex) · [Prior work and search notes](priority.md) · [Feedback checks](check.py) · [Exact noise checks](envelope.py)

[Companion, 11 pages](onset.pdf) · [LaTeX](onset.tex) · [First groupings and repeated stimulation](#when-can-a-return-keep-itself-going)

Three identical leaves have two ordered binary groupings. The device reads an interval of length two as an instruction to open a pair and an interval of length one as a request for a fresh leaf. It finishes a pair as soon as both children exist. The two histories issue the same numbers of short and long waits, in a different order.

| Grouping | Intervals | Total duration |
| --- | --- | --- |
| ((aa)a) | 2 2 1 1 1 | 7 |
| (a(aa)) | 2 1 2 1 1 | 7 |

The grouping is supplied once. A single scalar passes from each completed tree to its reader. The intervals then direct the construction of the next tree. A temporary parser and a stack are part of the device. They are cleared at each handoff.

## What to check first

1. **Theorem 1, pages 3–6.** A size-dependent error profile is achievable up to one constant factor exactly when its sum weighted by the number of ordered binary groupings is finite. Disjoint intervals explain necessity. The substantive question is whether one recursive Lipschitz join and two fixed expanding branches can meet this bound at all sizes with adversarial errors. The proof includes drift of pending operands at each later event.
2. **Theorems 4–5, pages 7–9.** Under uniform comparison of concatenated cylinder lengths, the worst width follows one exponential up to constants. Its rate agrees with the typical rate precisely for lengths comparable to a Bernoulli law, including a biased one. Compare the symmetric Markov example on page 9.
3. **Propositions 6–7, pages 10–11.** With six leaves, 42 groupings become distinguishable in eight intervals from a known handoff. The worst delay is ten intervals from unknown phase, or nineteen when only the upper bound of six leaves is given.

## When can a return keep itself going?

The paper starts with a tree. How could a first grouping form if the objects carry no names? And how many repetitions does a circuit need before a return can sustain another return? The [companion](onset.pdf) treats these questions in separate models.

1. **First grouping, page 2.** Four identical objects meet in pairs. After the first meeting all histories look alike up to renaming. The second meeting decides between a balanced tree and a chain. The two shapes drive different rhythms of the same duration in the exact reader above. Variation comes from random meeting order.
2. **Stopping gain updates, pages 3–6.** In six of eight first routings of a triangle, a cell fires again at $12.2983507\ldots$ after the common firing. Keep all pulses in transit. Freeze the gains before $t_*=12.3103785\ldots$ and activity ends. Freeze them later and every allowed continuation is sustained. Theorem 1 treats the threshold tie separately.
3. **Which repetition, page 7.** With reciprocal gains starting at $0.30$, the third miss raises each gain past the one-pulse threshold after the pulse expires. Freeze the gains there. Withhold launch four and the pair stays silent. Supply it and the exchange continues without further input. Theorem 2 gives the count as a function of the starting gain.
4. **Saturation, pages 8–9.** Proposition 3 gives an infinite trajectory on which every feedback gain and recovery rate stays below its cap. The example uses a specified routing sequence. The probability of eventual saturation under independent routing remains open.
5. **Subjective experience, page 10.** The onset hypothesis distinguishes a first return, a capacity acquired in silence and an active loop that sustains itself. The interventions separate those events. Identifying any of them with experience would require independent evidence.

## Reproduction

### Main paper

Run in this directory with Python 3.10 or later and the standard library. The recorded outputs used Python 3.12.16 with assertions enabled.

```sh
python3 -B check.py > actual.txt
diff -u checks.txt actual.txt
python3 -B envelope.py > actual-envelope.txt
diff -u envelope.txt actual-envelope.txt
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
```

The PDF uses the packages in [layout.tex](layout.tex) plus TikZ. No external figures, scripts or shell escape are required.

- [check.py](check.py) enumerates 6,918 histories through ten leaves. It runs three noiseless passes with the ordinary doubling reader on each, checks every prefix count and determines worst delays by comparing periodic windows across all phases. It tests a swap of the roots, a forced common grouping and the Markov example. The exact dyadic pair is a representation of a scalar. Its denominator is determined by the value. The join routine here evaluates only the restriction to noiseless centers. [Recorded output](checks.txt).
- [envelope.py](envelope.py) uses a finite, nonmonotone six-size profile. It computes a piecewise constant density exactly on 16,384 cells. A step prepends or deletes one bit. Any walk reduces to a deletion followed by a prepended word, with cancellation of redundant steps. Thus the finite maximum agrees with the envelope in the proof. A fourth step cannot improve on the unit floor. The program propagates whole intervals of possible errors through 65 trees, including drift while operands wait. It also checks adjacent plateau bounds along both axes. [Recorded output](envelope.txt).

### Companion

Use the same directory in a full checkout. The standard library suffices for `onset.py`, `uncapped.py` and `repeat.py` without flags. The two triangle simulations and the `--native` option use the existing [cell simulator](../../learning-manufacture/dichotomy/read-at-entry/cell.py) and require NumPy and SciPy. Recorded runs used Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0 with assertions enabled.

| Check | Script | Recorded output |
| --- | --- | --- |
| All 18 merger histories, eight routings and 1,323 perturbed arrival pairs | [onset.py](onset.py) | [onset.txt](onset.txt) |
| Recovery, gain and link interventions, then a second launch after silence | [native.py](native.py) | [native.txt](native.txt) |
| Four gain freeze times on the six active routings | [cutoff.py](cutoff.py) | [cutoff.txt](cutoff.txt) |
| Four starting gains, three delay pairs and the withheld launch | [repeat.py](repeat.py) | [repeat.txt](repeat.txt) |
| Rational enclosures for the unsaturated trajectory and its invariant region | [uncapped.py](uncapped.py) | [uncapped.txt](uncapped.txt) |

```sh
for name in onset native cutoff uncapped
do
    python3 -B "$name.py" > "actual-$name.txt" && diff -u "$name.txt" "actual-$name.txt" || exit 1
done
python3 -B repeat.py --native > actual-repeat.txt
diff -u repeat.txt actual-repeat.txt
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode onset.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode onset.tex
```

The native runs sample finitely many future delays. The claims for all continuations and for infinite time depend on the arguments in the companion.

## Scope

The model assumes exact symbol decisions given the perturbed state, distinguishable waits, and reliable parser control. The error budget shrinks with size. Unbounded temporary depth is allowed. General existence does not imply a finite parameterization. The tests illustrate the arguments, and do not certify them. No Lean formalization is included.

The observable history in the main paper is an ordered tree. Its results address reproduction and distinguishability after an initial grouping. The companion supplies an anonymous starting rule in the exact example. Its separate cell experiments use specified port gains, delays and launch pulses. Deriving the parser from the cell equations and identifying a criterion for subjective experience remain open. The prior work notes concern the main paper.

Nicolas Breuillaud coordinates Kernel R and posed the questions about grouping, memory, rereading and the onset of experience. ChatGPT (OpenAI) developed the models and proposed proofs, wrote the papers and code, and reviewed prior work for the main paper.
