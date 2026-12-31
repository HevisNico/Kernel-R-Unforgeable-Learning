# Can a rhythm reproduce its own grouping?

[Paper, 13 pages](paper.pdf) · [LaTeX](paper.tex) · [Prior work and search notes](priority.md) · [Feedback checks](check.py) · [Exact noise checks](envelope.py)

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

## Reproduction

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

## Scope

The model assumes exact symbol decisions given the perturbed state, distinguishable waits, and reliable parser control. The error budget shrinks with size. Unbounded temporary depth is allowed. General existence does not imply a finite parameterization. The tests illustrate the arguments, and do not certify them. No Lean formalization is included.

The observable history is an ordered tree. The results address reproduction and distinguishability after an initial grouping. They do not establish spontaneous formation, subjective experience, or implementation by the native Kernel R cell.

Nicolas Breuillaud coordinates Kernel R and posed the question of grouping, memory and subsequent timing. ChatGPT (OpenAI) developed the model and proposed proofs, wrote the paper and code, and reviewed prior work.
