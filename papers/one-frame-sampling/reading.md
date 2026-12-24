# When reading changes the reader

**Kernel R · 23 December 2026** · For independent review

[Paper, 20 pages](reading.pdf) · [LaTeX](reading.tex) · [Finite checks](check_reading.py) · [Recorded output](reading-checks.txt) · [Back to the series](README.md)

A device reads a stored symbol. A second device supplies a copy at the same time and lets the reader rest. How can we tell whether using the reader changes its next use?

## A matched replay

[Page 4](reading.pdf#page=4) gives a family of two-state devices. In ordinary operation all have identical laws for the complete history of states, actions and outputs. Replace a live reading by a matched replay while the device is ready. The probability of reading again can now take any value from zero to one. In one device the probability stays at one half. In another it rises to one.

The intervention changes a combination of state and operation that ordinary observation never samples. [Page 18](reading.pdf#page=18) gives controls for a cue from the apparatus, a change in load and a change in the availability of the reader.

## Which difference lasts?

| Pages | Result | Assumption to check |
| --- | --- | --- |
| [6–8](reading.pdf#page=6) | Theorem 2, Corollary 3 and Theorem 4 bound the sum of guaranteed effects at one response. A saturated one-bit mechanism gives geometric weights. | The two branches receive the same continuation. For the geometric law, the operation rules are fixed and the orientation is positive. |
| [9–11](reading.pdf#page=9) | Theorem 5 reduces the best guaranteed test at unknown delays to the terminal classes of the combined transition graph. | All finite operation words are allowed, including the empty word. A single test must handle every word. |
| [12–14](reading.pdf#page=12) | With $m\ge2$ terminal classes, Theorem 6 gives order $\epsilon^{-m/2}$ for the maximal number of steps with gap at least $\epsilon$ along one path. | The test can depend on the prefix. The matching family allows more transient states as $\epsilon$ decreases. |
| [15–17](reading.pdf#page=15) | Proposition 7 and Theorem 8 ask how much memory is needed to tell a return from an independent draw. | This is a separate experiment. It varies the relation between the local signal and the return while preserving the marginals. |

The last experiment uses two fair signs. A live return may reverse them together. An independent replay draws two new signs. Storing either original sign loses the distinction under a fair reversal. Storing whether they agreed gives guaranteed accuracy $3/4$, even if the device could instead have stored both signs. The only two optimal deterministic one-bit encoders exchange the labels of the same comparison.

See also [What survives every continuation?](continuation/README.md) for a distinction between persistence and inference. [When can a system start over?](restart.md) asks when overlapping effects force a convention to survive. The papers do not infer felt experience or the origin of a comparator from a successful test.

## Verification

Run the following commands in this directory with pdfLaTeX and Python 3.10+ using the standard library. The figures are in the source.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error reading.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error reading.tex
python3 check_reading.py > actual-reading.txt
diff -u reading-checks.txt actual-reading.txt
```

The script checks 72,097 complete response tables, 6,561 deterministic map and starting-state cases, 625 stochastic absorbing examples and 1,770 encoders under five choices of symmetry and weights. The geometric construction uses floating-point trigonometry with tolerance $10^{-12}$. Other checks use integers and exact fractions. The finite examples cannot establish the general bounds. [Page 20](reading.pdf#page=20) gives references and research roles. Independent review is pending.
