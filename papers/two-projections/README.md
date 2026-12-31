# Two projections of the same memory test

**Kernel R · 31 December 2026 · Research note for independent review**

[Paper, 17 pages](paper.pdf) · [LaTeX](paper.tex) · [Layout](layout.tex) · [Proof and prior-work review](priority.md) · [Search log](search-log.md) · [Verification archive](verification.zip) · [Test guide](TESTS.md)

Keep the curriculum, the input bits, the positions of their literals and the weight of the word fixed. Change where the remaining ports display zero symbols. Can this change the cost of certifying every rejected input?

## The comparison

On one simple 3-uniform, 4-regular $A_5$ host with an expanding incidence graph, both projections give

$$
\left[\sum_i x_i\equiv 1\pmod 2\right]\lor
\left[\sum_i y_i\equiv 1\pmod 3\right].
$$

A single linear-size circuit reads either image. Each bit flip changes eight ports. The fraction rejected tends to one third. On **each** rejected input, the minimum number of products in (1) is exponential in the number of ports on the wide projection and linear on the thin one, over every fixed finite field. The graphs and projections do not depend on the field.

A product in (1) has one factor per free physical variable. It must vanish whenever its assigned residual line holds. It is the restriction on the support of each product that makes the question nontrivial.

## Where to start

| Pages | Result | What to check |
| --- | --- | --- |
| [2–3](paper.pdf#page=2) | Theorem 1 and the certificate model | The test is ordinary membership on the two images. |
| [4–8](paper.pdf#page=4) | A change of fixed coordinates | The same three classes of chords, six pins per master bit and the one face that reads the left value. |
| [9–11](paper.pdf#page=9) | Theorem 2 gives the exact scope width for inconsistent flows | The characteristic of the coefficient field matters. The lower bound uses a walk of nontrivial phase and then removes backtracking. |
| [12–14](paper.pdf#page=12) | Theorem 3 bounds the physical cost from below | After merging parallel rays, the same random linear functionals contract every product. |
| [15–16](paper.pdf#page=15) | An upper bound on all physical assignments | The linear bound uses a command tree whose leaves follow the thin order. The flags can disagree. |
| [17](paper.pdf#page=17) | Checks, references and research roles | The scripts check finite components of the argument. |

## Relation to the memory question

[One cut in a regular host](../one-cut/paper.pdf) supplies the regularization and local Boolean tests. Here all controls are present. A variable with four singleton cells can display different values at different occurrences. This is a question about rejecting a word, distinct from separation across a fixed cut.

The comparison rules out a polynomial upper bound on this certificate cost in terms of host size and the circuit size of the **projected** function. The hypothesis `MemLowerBound` in [Spine.lean](../../learning-manufacture/lean/Spine.lean) quantifies over circuits correct on the entire cube. The results leave that hypothesis open.

## Reproduction

~~~sh
sh verify.sh
sh build.sh
python3 -B bundle.py
~~~

See [TESTS.md](TESTS.md) for requirements, [checks.txt](checks.txt) for the recorded output and [priority.md](priority.md) for the points most in need of review.

Nicolas Breuillaud coordinates Kernel R and proposed studying residual tensor cost for memory lower bounds. ChatGPT (OpenAI) developed the arguments and prepared the paper and checks with assistance from other AI agents. Independent review is pending. No new Lean proof or priority claim is made.
