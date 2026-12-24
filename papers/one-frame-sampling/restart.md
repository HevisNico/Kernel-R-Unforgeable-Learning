# When can a system start over?

**Kernel R · 23 December 2026** · For independent review

[Paper, 16 pages](restart.pdf) · [LaTeX](restart.tex) · [Finite checks](check_restart.py) · [Recorded output](restart-checks.txt) · [Related paper](reading.md) · [Back to the series](README.md)

A single command must keep all active receivers working. Overlapping receivers must agree on what each command means. Every receiver eventually leaves. Can the device still be bound by an earlier convention forever?

## Start with three installations

[Page 3](restart.pdf#page=3) gives two histories in which exactly one receiver remains after each of the first two slots. In one history the first receiver has gone. In the other it is still there. There is one pause slot. The two histories require opposite decisions about when to spend it.

With independent lifetimes uniform on $\{1,2,4\}$, there are 27 equally likely histories. A fixed schedule succeeds in 14. Even a record of all earlier counts allows at most 15. Knowing whether the first receiver has left allows 16, exactly the number feasible with advance knowledge of all lifetimes. This comparison uses bounded lifetimes.

## The last free boundary

With one installation per slot and independent lifetimes of distribution $F$, the probability of a free boundary at $n$ is $u_n=\prod_{j=1}^n F(j)$. Each free boundary renews the process. This part uses classical [renewal and coverage results](https://arxiv.org/abs/1511.05637) and [random exchange processes](https://doi.org/10.1017/jpr.2023.76).

Take $F(k)=k/(k+c)$ with $c>1$. Lifetimes are finite almost surely and have infinite mean. Without pauses the last free boundary is finite almost surely. For $c=2$ it has infinite mean. At a free boundary the probability of no later one is $1/2$. For a controller observing only the free or occupied record, [page 6](restart.pdf#page=6) finds the first gap giving 99% conditional confidence. It takes 91 occupied boundaries. A finite announcement can still be wrong.

## Choosing when to pause

[Theorem 3](restart.pdf#page=8) gives a series test for nondecreasing cumulative pause budgets $B(n)=o(n)$. At installation $n$ a controller can ask whether all receivers through index $n-a$ have expired, for any integer $0\le a\le A(n)\le B(n)$. It can repeat queries while waiting. The age information and clock are assumed available.

For $B(n)=\lfloor n/(\log n)^\beta\rfloor$ at large $n$, with $\beta>0$, the following conditions are necessary and sufficient for infinitely many free boundaries almost surely.

| Available information | Condition |
| --- | --- |
| Schedule fixed in advance | $\beta\le1/c$ |
| Only whether the line is empty | $\beta\le1/c$ |
| May set aside up to $B(n)$ recent receivers in a query | $\beta\le1/(c-1)$ |
| All future lifetimes | $\beta\le1/(c-1)$ |

The last two rows agree on this threshold. They can differ on the probability of success with just one pause, as on [page 7](restart.pdf#page=7). The finite example about exact counts does not give a threshold for count observations.

- [Pages 9–10](restart.pdf#page=9) construct schedules and deal with dependence between trials. At a trigger, the most recent group still has its original joint lifetime law.
- [Pages 11–13](restart.pdf#page=11) bound a fixed schedule at multiple scales and reduce the first possible positive answer to a path of negative answers. This reduction includes answers that arrive during a pause.
- [Pages 14–15](restart.pdf#page=14) state where the common-command assumption enters. Separate control lines, cancellation or unrestricted waiting can remove the obstruction.

[Keeping the next change possible](change.md) and [Remembering enough to choose later](choice.md) ask which choices memory can preserve. Here the control objective is specified in advance. Establishing that an observation is useful leaves open how a device could acquire it.

## Verification

Use pdfLaTeX and Python 3.10+ with its standard library in this directory.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error restart.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error restart.tex
python3 check_restart.py > actual-restart.txt
diff -u restart-checks.txt actual-restart.txt
```

The script checks the renewal identities with rational arithmetic and enumerates 82,468 weighted paths for a single pause. For each of two lifetime laws it checks 60,480 paths over two successive search windows, conditioning on the first trigger and outcome. Another 108,045 comparisons include 1,085 positive answers strictly inside a pause. Lifetimes beyond the relevant horizon are collected in one outcome. The tests cover finite cases. The infinite-horizon claims rest on the proposed proofs. [Page 16](restart.pdf#page=16) lists references and research roles. No priority claim or formal verification is made.
