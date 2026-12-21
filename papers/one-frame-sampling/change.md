# Keeping the next change possible

**Kernel R · 21 December 2026** · For independent review

[Paper, 14 pages](change.pdf) · [LaTeX](change.tex) · [Finite checks](check_change.py) · [Recorded output](change-checks.txt) · [Back to the series](README.md)

A machine can keep moving after it has lost the ability to turn. We ask when it can keep at least two ways to change its behaviour, whichever offered change occurs. We also ask which differences in its history it must still be able to use.

The follow-up [Remembering enough to choose later](choice.pdf) separates reaching each destination when it is named early from keeping all of them available until a later decision. Its [guide](choice.md) describes the general test and the effect of erasing the same number of bits from differently organized records.

## Start with the record

Two journeys bring a device to the same position at the same time. Every step in the last hour can be identical. Yet the next turn to the right requires a different command in the two cases. A wrong command disables the device.

In the example on [page 7](change.pdf#page=7), each right departure from one particular position toggles the setting that determines the next such command. One bit of memory lets the controller preserve both directions forever. For any proposed length of recent history, the journeys can spend longer than that away from the critical position. Even an exact record of that interval then fails.

**A finite memory can preserve a distinction of unbounded age.** With $m$ settings the controller needs exactly $m$ memory values in addition to its observation. For $m>2$, some settings require the same command today. A sequence of right turns can force the conflict to appear later.

The general test on [page 6](change.pdf#page=6) examines what the controller could do after forgetting. Group the possible configurations that share a visible mode and a memory value. Each group needs a common set of actions. Each possible observation after a chosen action must take the entire resulting uncertainty into a single next group. This last condition is essential for the controller to update its own memory.

## Reading guide

| Pages | Result | Point to check |
| --- | --- | --- |
| [2–4](change.pdf#page=2) | Propositions 1 and 2 | Every outcome of every offered action must leave enough reserve. A single endlessly affordable route can coexist with the loss of choice. |
| [5](change.pdf#page=5) | History and the present state | Different paths can meet. Another example preserves every initial difference under common actions while the present mode alone reveals nothing about the latest action. |
| [6–7](change.pdf#page=6) | Propositions 3 and 4 | The selector of actions sees only the position. The hidden setting belongs to the device. Only memory inside the selector is charged. |
| [8–10](change.pdf#page=8) | Theorem 5 and Lemma 6 | A short period forces repeated visits to the same memory word. The construction changes the operational mode on each completed lap through that word's cycle. |
| [11–13](change.pdf#page=11) | Theorem 7 | The worst-case change requirement stays in force. Only the reader's error is averaged, under independent uniform choices. |

## If the system must also report its recent choices

Here the machine can be designed freely. Count all its distinguishable modes. A fixed reader gets the present mode alone. After every input, the mode must change, even on an indefinitely repeated command. There are $q$ actions, all available from every mode.

Remembering the last $\ell$ actions exactly takes $q^\ell+q$ modes under this requirement. Every word needs its own mode. Each constant word needs one extra mode because one more copy of the same symbol leaves the word unchanged. Alternating the two modes for that word suffices.

With two actions, three modes allow both changes indefinitely. Four allow perfect recall of the last choice. With three, the best long-run mean accuracy for independent fair choices is $5/6$. The [table on page 13](change.pdf#page=13) attains it. The two modes giving the same answer must have different observable effects under some probe. A private change of label alone would fail the test.

The paper also treats exclusion of the previous $h$ modes when $\ell\ge\max(h,2h-2)$. It does not settle the minimum outside that range. The tests concern available actions and consequences. They do not establish that a device spontaneously initiates an action or recognizes a history as its own. Those questions motivate the papers on [return](return.md) and [attribution](history.md).

## Background and verification

[Viability](https://doi.org/10.1137/0328044), [permissive control](https://www.prismmodelchecker.org/bibitem.php?key=DFK+14), [energy constraints](https://arxiv.org/abs/1909.07653) and [imperfect information](https://doi.org/10.1017/CBO9780511973468.007) provide the background to the first four propositions. The counting argument uses the shift of a word and [periodicity](https://doi.org/10.1090/S0002-9939-1965-0174934-9). See [page 14](change.pdf#page=14) for the references and research roles. This is a selective comparison. No priority claim is made.

Run in this directory with pdfLaTeX and the packages in the preamble. The checks use the Python 3.10+ standard library.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error change.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error change.tex
python3 check_change.py > actual-change.txt
diff -u change-checks.txt actual-change.txt
```

The checks compare the reserve recursion with deletion on explicit balances, distinguish the required commands for up to 16 settings and check 540 paths ending at equal times within each group. They test 368,728 paths in 50 constructions, solve 31 finite balance systems over the rationals and enumerate all 64 deterministic three-mode rules paired with binary readers under the stated constraints. Independent review is pending. No Lean formalization is claimed.
