# Can a rhythm reproduce its own grouping?

**Kernel R** · [Prior work and search notes for the main paper](priority.md) · [Reproduction](#reproduction)

| Question | Paper | Source |
| --- | --- | --- |
| Can a rhythm reproduce its own grouping? | [13 pages](paper.pdf) | [paper.tex](paper.tex) |
| When can a return keep itself going? | [11 pages](onset.pdf) | [onset.tex](onset.tex) |
| The robot continues. What holds? | [8 pages](holding.pdf) | [holding.tex](holding.tex) |
| Can the rhythm stop and the difference hold? | [6 pages](pause.pdf) | [pause.tex](pause.tex) |
| Where does the first difference come from? | [9 pages](punctuation.pdf) | [punctuation.tex](punctuation.tex) |
| Can rereading choose a direction? | [9 pages](arrow.pdf) | [arrow.tex](arrow.tex) |
| Is the past the side that holds? | [9 pages](past.pdf) | [past.tex](past.tex) |
| Can a return recognise itself? | [11 pages](recognise.pdf) | [recognise.tex](recognise.tex) |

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
5. **Rereading, page 10.** A trace could form in silence and later be used to construct a present episode. The next two notes ask which effects of earlier interactions survive when activity continues or stops. Identifying a subjective episode requires independent evidence.

## What survives a change of activity?

Two cells fire together in one history and $0.20$ time units apart in the other. The mean firing date is the same. A reader sees only the current pair, with no names or absolute time origin. It can measure the gap. Both notes use this test.

| Intervention | Does the rhythm continue? | Can the two histories be distinguished? |
| --- | --- | --- |
| Equal delays after the first pair | Yes | Yes. The leading cell alternates and the gap is preserved. |
| Uncorrected delay errors of at most $0.01$ per link | Yes on the collision paths | The gaps can coincide at the fifth renewal and remain equal. |
| Delete every pending arrival, then give a common restart | Only after the restart | The original pair restarts in synchrony in both cases. |
| Send one extra copy per cell before the cut and allow the gain write to finish | Only after the restart | The same signal recovers the original gap after any wait at rest. |

### The robot continues. What holds?

In the [timing theorem on pages 5–6](holding.pdf#page=5), each link can correct its delay by at most $r$ before an error of at most $\varepsilon$ acts, with $r+\varepsilon\le 0.10$. The controller can compare both dates of the current pair. A single rule can preserve the distinction indefinitely exactly when $r\ge\varepsilon$. Below this boundary, the guarantee through $n$ renewals is equivalent to $4n(\varepsilon-r)+2r<0.20$. The correction is a specified link rule. Its emergence through training remains open.

[Page 7](holding.pdf#page=7) changes two pending arrival dates during a common closure. Two copies of the same initial history then settle into different rhythms. A later rhythm can identify the maintained relation even when its origin cannot be verified.

### Can the rhythm stop and the difference hold?

The [restart experiment on pages 2–4](pause.pdf#page=2) uses one additional echo per cell with a calibrated delay. At the cut both spare gains are still equal. During the ensuing silence the first local reopening allows one gain to change in the staggered case. Blocking this write restores synchrony in both histories. Allowing it to finish preserves the distinction through repeated cuts and identical restarts.

The [triangle experiment on page 5](pause.pdf#page=5) uses the original two delays and no extra route. After the first relaunch clears residual charge, the same read protocol gives firing spreads of $0$ and approximately $0.147469$ according to the initial routing.

## Where does the first difference come from?

All cells start together with every port gain equal to $2$. One common launch starts each experiment.

1. [Exact symmetry, pages 2–3](punctuation.pdf#page=2). Three cells with identical delays produce a first interval of $12.0245724$ followed by intervals of $11.4947943$. Stopping the two sensor contributions to recovery separates a miss from a sustained return at $11.33099554$ after the common firing. No cell leads.
2. [First write, pages 4–5](punctuation.pdf#page=4). Two reciprocal cells each send an ordinary copy with independent fair fluctuations of $\pm 0.005$ around $11.3$ and an echo with fixed delay $0.55$. No firing gap is supplied. The echo gain first changes after about $33.05$ returns on average. The link fluctuations are an explicit assumption.
3. [Same dates, different gains, pages 6–7](punctuation.pdf#page=6). Record both firing dates at every return without identifying the cells. Two runs can first have identical records but different unordered echo gains at return 18. Requiring a simultaneous final pair moves that boundary to 22. In the example, two equal writes land on one cell or on different cells. A common read after all traffic has been removed gives a gap of about $0.026142$ or zero. Blocking either write removes the difference. A separate intact circuit uses a long path to supply its own first read.
4. [Frequency and saturation, pages 8–9](punctuation.pdf#page=8). The earliest synchronous ambiguity is rare. The first write occurs almost surely even for arbitrarily small nonzero fluctuations in the stated law. Repeated writes can eventually fill both gains and erase the distinction on the specified family of records.

## Can rereading choose a direction?

The earlier cells have a direction of recovery and learning. The [sixth paper](arrow.pdf) uses a separate stochastic model in which every raw record and its reversal have exactly the same probability. Three marks define a comparison. The middle mark can repeat one neighbour, the other or neither. Adjacent comparisons interact through the anchor they share.

1. [Neutral preparation and onset, pages 2–5](arrow.pdf#page=2). Condition on a middle column with no matches. Neither side of the line is preferred. For coupling above $3/2$ a fluctuation can grow into a common orientation. For a fixed threshold below the positive fixed point, passage takes order $\log n$ comparisons and the sign can persist for exponentially many comparisons with high probability. No finite group holds it forever.
2. [What survives a dip, page 6](arrow.pdf#page=6). Given only the successive column magnitudes, the correlation between the signs at the two ends is a product of local factors. One balanced column reduces agreement to chance. With 100 traces, coupling 2, outside magnitudes 0.60 and a middle imbalance of three, the conditional agreement is about 99.85%.
3. [Scale, pages 7–9](arrow.pdf#page=7). A wider reader can recover relative signs if it has all overlapping interval magnitudes. The overall sign remains undetermined. Local and collective threshold crossings can have very different frequencies. The model assumes a scale of comparison. It leaves the emergence of that scale and the interpretation of a selected side as the past open.

The score law is a synchronous mean-field three-state spin model. See [Bollé and Busquets Blanco](https://arxiv.org/abs/cond-mat/0408086) and the scope discussion on page 9.

## Is the past the side that holds?

The [seventh paper](past.pdf) tests the choice made in the sixth. Fix the side using a different column. Hide all the anchors, including the one shared with the test. Give the reader one intervening mark.

1. [Two tasks, pages 2–3](past.pdf#page=2). In the three-symbol example, the selected side wins when the reader names the nearest symbol, $9/13$ against $6/13$. The other side wins when the reader tries to name a symbol different from the hidden one. Theorem 1 classifies the two experiments for any alphabet of size at least three under the stated symmetry.
2. [Changing the depth, pages 4–6](past.pdf#page=4). One step farther away the exact guesses favour the other side, $12/26$ against $11/26$. A different comparison holds at every depth. With the reading rule of Theorem 2, the cumulative reduction in squared prediction error favours the selected side or ties whenever $A^2>B^2$. The proof allows long memory. It also covers decreasing weights and, after summing over a basis of features, stationary finite alphabets without reversal symmetry.
3. [Near balance, page 7](past.pdf#page=7). For an adjacent test with excess repetition probability $s$ and probability $c$ of neither repetition, the coefficient of the cumulative gain for the original marks is exactly $s^3/(1+c)$. Independent content copied on a match gives $s(1-c)$ instead.
4. [Changing the source, pages 8–9](past.pdf#page=8). Sampling the present mark first and producing its neighbours can give the same distribution of complete records as starting from either neighbour. A replacement experiment distinguishes the specified mechanisms. The reading alone cannot identify which event occurred first.

## Can a return recognise itself?

The [eighth paper](recognise.pdf) gives two branches of a system noisy traces of the same fluctuations. A common pulse can start the next encounter. Exchange one branch with that of an independent copy. The statistics of each incoming trace are unchanged. Does the pulse still occur?

1. [Two separate answers, pages 2–3](recognise.pdf#page=2). Theorem 1 bounds the agreement of any two balanced binary readings without a shared polarity. With correlation $0.1$ they agree at most $50.5$ percent of the time, even with known correspondence.
2. [A joint decision, pages 4–5](recognise.pdf#page=4). Keep the circular order while removing the starting point, direction and polarity. With 16,384 sites at the same correlation a joint reader distinguishes an intact pair from an exchange with accuracy above $99.9999$ percent for equal priors. After a full shuffle the optimum falls below $50.26$ percent.
3. [The transition, pages 6–8](recognise.pdf#page=6). Write $d$ for the number of sites and $\rho$ for the correlation of paired signs. If $\sqrt d\,\rho-\sqrt{2\log d}$ tends to $x$, the least equal-prior error tends to $\Phi(-x)/2$. The proof accounts for the dependence between all circular alignments.
4. [Feedback, pages 9–11](recognise.pdf#page=9). Each successful encounter supplies one of its traces to the next. With the parameters of Theorem 5 at 16,384 sites, the probability of 2,980 returns exceeds $99.96$ percent. Even among surviving chains, comparing just two rings four steps apart gives accuracy below $50.35$ percent against an independent replacement. A reader given the intervening rings can find a break in the chain. The comparison and the feedback are supplied. The paper does not infer a subject from the pulse.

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

### Timing and interruption

The new scripts run the analytic checks with the standard library. The recorded outputs also include the native simulations. Use the same checkout and dependencies as above.

```sh
set -e
cell=../../learning-manufacture/dichotomy/read-at-entry/cell.py
for name in holding pause
do
    python3 -B "$name.py" --cell "$cell" > "actual-$name.txt"
    diff -u "$name.txt" "actual-$name.txt"
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$name.tex"
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$name.tex"
done
```

- [holding.py](holding.py) checks 5,151 pairs of timing bounds with rational endpoints. Ten native runs cover 260 return firings, including an exchange of schedules, a collision, correction and two interventions during closure. Twenty additional probes test the response of a fresh cell. [Recorded output](holding.txt).
- [pause.py](pause.py) checks the gain write, reversed firing order, removal of the extra copy, partial and blocked writes, delay variations and repeated restarts after waits of 0, 30 and 300 time units at rest. The two triangle histories use identical relaunches. [Recorded output](pause.txt).

### First differences

Use the same simulator and dependencies as for the restart experiment.

```sh
set -e
cell=../../learning-manufacture/dichotomy/read-at-entry/cell.py
for name in equal punctuation
do
    python3 -B "$name.py" --cell "$cell" > "actual-$name.txt"
    diff -u "$name.txt" "actual-$name.txt"
done
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode punctuation.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode punctuation.tex
```

- [equal.py](equal.py) checks the identical triangle, both sides of the recovery threshold, six further intervals and three waits. [Recorded output](equal.txt).
- [punctuation.py](punctuation.py) counts walks by recurrence and checks the matched histories, link counts, blocked writes, common reads and three long paths. The selected trajectories test the proof. They do not estimate the probability of the event by sampling. [Recorded output](punctuation.txt).

### Rereading and reversal

[arrow.py](arrow.py) uses the standard library. The rational checks cover 6,561 score paths and the script enumerates 3,888 raw one-row records. Finite-size estimates use the transition matrix in floating point. The script does not use a random seed or sample trajectories. [Recorded output](arrow.txt).

```sh
python3 -B arrow.py > actual-arrow.txt
diff -u arrow.txt actual-arrow.txt
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode arrow.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode arrow.tex
```

### Reconstructing the past

[past.py](past.py) uses the standard library. The finite checks use fractions for 7,098 channel comparisons, 27 choices of column magnitudes, four content laws, 100 tests of the preference identity and 4,536 replacements across seven possible sources. The final limit diagnostic uses floating point. [Recorded output](past.txt).

```sh
python3 -B past.py > actual-past.txt
diff -u past.txt actual-past.txt
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode past.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode past.tex
```

### Recognition across a STOP

[recognise.py](recognise.py) uses the standard library. The finite checks cover 4,900 balanced reader pairs, 12 comparisons with different sets of permitted alignments, 56 two-shift products and five rounds of a six-site feedback example. The large examples evaluate analytic bounds in floating point. [Recorded output](recognise.txt).

```sh
python3 -B recognise.py > actual-recognise.txt
diff -u recognise.txt actual-recognise.txt
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode recognise.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode recognise.tex
```

## Scope

The model assumes exact symbol decisions given the perturbed state, distinguishable waits, and reliable parser control. The error budget shrinks with size. Unbounded temporary depth is allowed. General existence does not imply a finite parameterization. The tests illustrate the arguments, and do not certify them. No Lean formalization is included.

The observable history in the main paper is an ordered tree. Its results address reproduction and distinguishability after an initial grouping. The companion supplies an anonymous starting rule in the exact example. Its separate cell experiments use specified port gains, delays and launch pulses. Deriving the parser from the cell equations and identifying a criterion for subjective experience remain open. The prior work notes concern the main paper.

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and posed the questions about grouping, rereading, the onset of experience and what can hold through an interruption. ChatGPT (OpenAI) developed the models and proposed proofs, wrote the papers and code, ran the checks and reviewed prior work for the main paper. Independent review is welcome.
