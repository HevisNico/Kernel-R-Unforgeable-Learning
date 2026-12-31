# When must a common signal depend on local randomness?

**Kernel R · 28 December 2026 · Research manuscript for independent review**

[Paper, 15 pages](paper.pdf) · [LaTeX](paper.tex) · [Related work and review questions](priority.md) · [Search notes](search-log.md) · [Expected output](checks.txt)

A network of $n$ sites must reproduce one draw from a known distribution. Each site can use local randomness, consult a few earlier outputs and receive a single common message. How much does it matter whether the sender saw the local draws before writing that message?

## A numerical example

Take a uniform word of a random binary linear code of rate 0.60 and flip each bit independently with probability 0.04. Give the simulator 0.20 broadcast bits per site. The three experiments below all target **the same distribution**. Only the simulator changes.

| Sender and equipment | Proposed asymptotic cost per site | With a budget of 0.20 |
| --- | ---: | --- |
| The message is independent of all local draws | 0.6000 | Error tends to one |
| The sender sees the draws and all noise is optional | 0.1577 | Error tends to zero |
| The sender sees the draws but each site must then undergo a fresh 4% flip | 0.4000 | Error tends to one |

Theorem 4 adds an inverse statement. With no compulsory flips, a message of entropy at most $0.20n+o(n)$ that achieves vanishing error must carry at least $0.1426n-o(n)$ bits of mutual information about the sources. The observation law alone cannot identify a causal history. Both the budget and the restrictions on the simulator matter.

## Reading guide

| Pages | Result | Main qualification |
| --- | --- | --- |
| [2–4](paper.pdf#page=2) | Theorem 1 and two constructions | One large record. The code is known to all participants. |
| [5–7](paper.pdf#page=5) | Lemma 2 controls the probability outside a short list | The error set is fixed independently of the random code. The rules and the label kernel may depend on the code. |
| [8–9](paper.pdf#page=8) | Lemma 3 and the exponential converse | The message and the order precede the compulsory flips. Only post-flip values can be read later. |
| [10](paper.pdf#page=10) | Theorem 4 gives a trade-off for entropy and information | A rare expensive branch can help at nonzero error. |
| [11](paper.pdf#page=11) | Theorem 5 gives the Gaussian transition | No compulsory noise in the informed case. The bit budget stays below dimension by a linear margin. |
| [12](paper.pdf#page=12) | Proposition 6 separates two targets of equal entropy | All marginals up to a positive fraction of coordinates agree. |
| [13–15](paper.pdf#page=13) | Two independent copies, finite checks, literature and AI use | The two-copy example allows separate reads within each copy. |

## Assumptions

Draw a uniform $k$-dimensional binary subspace, fix it, and take $k/n\to R$ with $0<R<1-h_2(p)$. Write $p$ for the target flip probability and $0\le r\le p$ for the compulsory flip probability. With high probability over the subspace, the proposed thresholds for vanishing total variation error are

$$
B_{\rm obl}=R,\qquad B_{\rm inf}=\min\{R,1-R-h_2((p-r)/(1-2r))\}.
$$

Each site has a bounded set of available independent sources. Each source directly serves a bounded number of sites. Each site may adaptively query a bounded number of earlier recorded bits at arbitrary distance. Total depth, source alphabets and design complexity are unrestricted. A source available directly to all sites would invalidate the lower bound. No claim concerns computation time or simulation during an interactive experiment.

The [expanding fraction](../canonical-core/README.md) prices the potential of a family of graphs in other models. Proposition 6 concerns the price of **a specified law** even on a common allowed graph with expanding fraction one. See also [shared randomness](../shared-randomness/README.md), [cycle observations](../cycle-observations/README.md) and [sampling costs](../memory-and-sampling/README.md).

## Reproduce

From this directory use Python 3.10 or later with assertions enabled, a POSIX shell and a TeX Live installation including the packages in [layout.tex](layout.tex).

```sh
sh verify.sh
sh build.sh
```

[check.py](check.py) tests the two-execution cut argument, predictable distances and rank moments. [protocols.py](protocols.py) checks the conditional adjustment, quotient smoothing, the two-copy construction and the rate table. Both use the standard library. The printed rates use floating point. The finite distribution comparisons use fractions. The PDF build runs twice with shell escape disabled.

These tests do not certify the asymptotic proofs. No new statement has been formalized in Lean. The manuscript discloses AI assistance on page 15.
