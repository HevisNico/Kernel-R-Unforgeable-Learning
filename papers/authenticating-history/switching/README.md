# Switching a Kernel R opening

**Nicolas Breuillaud** · Research notes for review · 14 December 2026

[Appendix B.2](../binary.tex) asks whether two ways of generating the same public record can make changing a known opening difficult. These notes study the case where every attainable record has exactly one opening at each pin. The holder sees all the source bits.

1. [How hard is it to switch a Kernel R opening?](quadratic-switch.md) proves a two-way reduction for square branches. At either pin the number of free bits equals the output length. The reduction from binary quadratic permutation inversion preserves the success probability on uniform instances, even when the source opening is supplied. Section 7 explains why a rectangular host cannot always be reduced to the square case by linear projection.
2. [Quadratic permutations with a hidden cycle](cycle-inversion.md) gives a normal form, a matching criterion and an inversion algorithm. When the polar map is a full cycle in unknown bases, a polynomial-time calculation recovers those bases. In the recovered coordinates two guesses for one bit suffice. The integration check uses this algorithm inside the first note's construction.

The equivalence concerns a promise problem. Proving one-wayness would require a separate average-case lower bound against all polynomial-time algorithms. The cycle theorem excludes a candidate family. Both proofs await independent review and Lean formalisation. The main manuscript and its two enrolment rules are unchanged.

## Reproduce the results

Use Python 3.10 or later with assertions enabled and no external packages. From this directory run

~~~sh
python3 -I -B quadratic_switch.py > actual-quadratic.txt
diff -u quadratic-results.txt actual-quadratic.txt
python3 -I -B cycle_inversion.py --full --kernel > actual-cycle.txt
diff -u cycle-results.txt actual-cycle.txt
~~~

For a shorter run omit `--full` to skip the dimension-13 enumeration. The `--kernel` option runs both pin directions through the companion compiler.

| Program | Expected output | Scope |
|---|---|---|
| [quadratic_switch.py](quadratic_switch.py) | [quadratic-results.txt](quadratic-results.txt) | Finite checks of the reductions, block decomposition and rectangular example |
| [cycle_inversion.py](cycle_inversion.py) | [cycle-results.txt](cycle-results.txt) | Normal form, direct image checks, propagation, hidden bases and Kernel R integration |

The experiments check finite instances and implementations. The proofs in the notes carry the general claims.

## AI assistance

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

The [repository statement](../../../README.md#origin-ai-assistance-and-license) applies. See the [code licence](../../../LICENSE) and [documentation licence](../../../LICENSE-docs.md).
