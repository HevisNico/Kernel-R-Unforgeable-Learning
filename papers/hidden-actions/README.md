# When can a hidden past still choose an action?

**Kernel R · 30 December 2026 · Research manuscript for independent review**

[Paper, 16 pages](paper.pdf) · [LaTeX](paper.tex) · [Proof and prior-work review](priority.md) · [Search notes](search-log.md) · [Finite checks](checks.txt) · [Cell runs](hybrid.txt)

Train two copies of a six-cell network with the same nine lessons in two different orders. Then replay the five old lessons however you like. In the nominal equations every named spike has the same date across histories. Can the old order still choose the next action?

## Try the same command under both histories

Each network contains a left triple and a right triple. In either triple, $U$ takes $a,b$, $V$ takes $c,d$, and $R$ takes the two spikes after unit delays. All selected external lines receive a pulse together. The old masks are $A=ac$, $B=ad$, $C=bc$, $D=bd$, $E=abcd$, always the same on both triples. For command $P$ use $(abc,acd)$ and for $Q$ exchange the two masks. The action is the first of the two named outputs.

| Training order | Command | Left output time | Right output time | Action |
| --- | --- | ---: | ---: | --- |
| AABEACCDB | P | 1.85079152 | 1.73053958 | Right |
| AACEABBDC | P | 1.73053958 | 1.85079152 | Left |
| AABEACCDB | Q | 1.73053958 | 1.85079152 | Left |
| AACEABBDC | Q | 1.85079152 | 1.73053958 | Right |

All six cells fire on each command and each ordinary replay. These commands preserve the gains and the recovery parameters. They can be used again in any order. If a reader sees only the firing bits and starts afresh on every call, it can identify the history **twice**. Even with all simultaneous masks and adaptive queries within each call, it cannot guarantee a third correct answer. The proof is on page 15.

## What to read

- **Pages 3–7 and 15** compare the two observations on the same nominal [cell equations](https://github.com/HevisNico/kernel-R/blob/ef6a0ffbb18151fb4721f8c9617892c2e405bb12/model/CELL.md). The action still has a margin above 0.107 when the twelve used initial log-gains move independently by at most 0.003. This tolerance does not preserve exact equality of replay times in general.
- **Pages 8–11** give the exact reserve needed by a reader with $M$ persistent states in a synchronous integer model. A single persistent bit cuts the cost for three independent answers from $3t$ to $t+1$ when each may be requested $t$ times. The construction permits large networks and arbitrary probe counts.
- **Pages 12–14** bound the best small delay experiment on a fixed branch of first crossings. A separate learned example agrees on the dates and every first derivative. Its second derivatives differ.
- **Page 16** gives sources and the AI disclosure. See also the [common-command test](../one-frame-sampling/actions.md), [native read experiments](../../learning-manufacture/dichotomy/read-at-entry/results.md) and [trace rigidity](https://github.com/HevisNico/kernel-R/blob/ef6a0ffbb18151fb4721f8c9617892c2e405bb12/research/order-necessity/Lean/OrderRigidity.lean).

## Reproduce

From this directory use Python 3.10 or later with assertions enabled, a POSIX shell and a TeX Live installation with the packages in [layout.tex](layout.tex).

```sh
sh verify.sh
sh build.sh
```

The first command compares the output of four standard-library programs with [checks.txt](checks.txt). The second runs pdfLaTeX twice with shell escape disabled. The checks exercise finite parts of the arguments. There is no new Lean proof.

| Program | What it checks |
| --- | --- |
| [check.py](check.py) | Rational inequalities for the training table, timing, work, slot end and nominal masks |
| [reserve.py](reserve.py) | All 273 nonempty answer families on one to three bits for $t=1,2$, including the variant with numbered visits |
| [controller.py](controller.py) | The two-state game, all ordered pairs of defaults on those cubes, the dictionary and a compact implementation on three bits |
| [transfer.py](transfer.py) | 320 numerical responses on paired graphs through depth 256 and the learned example on page 14 |

### Continuous cell check

With NumPy and SciPy installed, run the following separately from the same directory in a checkout of this repository.

```sh
python3 -B hybrid.py
```

[hybrid.py](hybrid.py) checks the source hash of [cell.py](../../learning-manufacture/dichotomy/read-at-entry/cell.py) and runs it unchanged. Use `--cell PATH` to give the same file elsewhere, or `--nominal-only` to omit the four perturbation draws. [hybrid.txt](hybrid.txt) records a run with Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0. Floating-point details may vary. The tests use tolerances for the dates and require unchanged stored parameters across the command sequence.

These are simulations and arguments about specified equations. The paper does not claim a hardware demonstration, independent scientific verification or priority.
