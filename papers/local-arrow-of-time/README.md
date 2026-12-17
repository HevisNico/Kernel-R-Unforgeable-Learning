# Can every local observer miss the arrow of time?

[Paper, 28 pages](arrow.pdf) · [LaTeX](arrow.tex) · [Related work and repository sources](related.md) · [Main checks](check.py) · [Observation protocols](check_panels.py)

Imagine watching a network through movable sensors. Pick any sites, change them at every step, watch for as long as you like. Every observed pattern has exactly the probability it would have under independent fair coins. **Can the system keep an extensive memory of its past and still reveal the direction of time in just two complete frames?**

Yes, on some networks. The paper proposes a geometric criterion for when this can happen, and proves the converse for an entire class of local dynamics.

## Three ways to enter the paper

- **[Six bits, page 8](arrow.pdf#page=8).** A single moving sensor sees fresh fair bits forever. Jointly comparing two parities detects the direction. The complete system has 5.215 bits of time asymmetry per transition.
- **[Ninety-six bits, page 18](arrow.pdf#page=18).** Three observed sites per frame give exactly chance accuracy. A test on two full frames has error below 0.025% with equal priors. Four well-chosen sites per frame already suffice with repeated independent pairs.
- **[One incomplete frame per hundred, pages 21–22](arrow.pdf#page=21).** A finite-memory extension lets an observer see 99 complete frames of every 100, plus a limited view of the remaining frame. The observed movie still looks exactly like fresh noise. One complete window of 100 frames can reveal the direction with exponentially small error. This example uses 99 previous frames and a fixed larger alphabet.

## The criterion

For a known graph $G$ on $n$ sites let $a_k(G)$ be the minimum number of cut edges divided by $n$ over partitions into blocks of at most $k$ sites. A bounded-degree family is hyperfinite if $\sup_G a_k(G)$ tends to zero as $k$ grows. Paths and fixed-dimensional grids qualify. Expander families do not.

The main model is a stationary discrete-time Markov chain on binary sites. Each rule reads the old state and fresh random sources within a fixed graph radius. Sources are independent across sites and times. Nearby outputs can use the same source. The probability of either output bit given the input and all other output bits has a fixed positive lower bound. Labels stay fixed under time reversal.

**The proposed equivalence** identifies hyperfiniteness with the following guarantee. For every fixed range, probability floor and requested accuracy, some sensor budget independent of system size suffices uniformly over the model. The equivalence holds separately for each of the following tasks.

| Quantity | Access on hyperfinite families | Failure on other families |
| --- | --- | --- |
| Entropy rate per site | Two-frame distributions within blocks, error at most the boundary fraction | Fresh noise and a reversible system have the same records and different rates. |
| Path divergence from reversal per site and step | Same distributions, error at most the boundary fraction times the log inverse probability floor | The reversible and irreversible systems have the same entropy rate and mixing profiles. |
| Full transition law | A product predictor controls log loss per site for every input and output | Identical panels require incompatible likelihoods. |
| [Nonequilibrium MaxEnt bound](https://doi.org/10.1103/xgkj-dxzh) for local observations | At most twice the time-asymmetry error bound, plus an endpoint term vanishing with movie length | The bound can stay zero for all movie lengths although the true rate stays positive. |

The counterexamples on a nonhyperfinite family use **some** fixed range and floor on a subsequence. The uniform stationary law makes the information between adjacent frames equal to one minus the normalized entropy rate, in bits per site. The paper measures statistical irreversibility. A heat interpretation would require a model of the physical implementation.

## What changes with observation protocol?

| Pages | Result | What to check |
| --- | --- | --- |
| [2–7](arrow.pdf#page=2) | The criterion and the upper bounds | Only the interiors have independent noise across blocks given the old state. The local estimator and the MaxEnt bound are distinct objects. |
| [8–13](arrow.pdf#page=8) | The three systems and the geometric converse | Lemma 5 constructs a sparse matrix on the prescribed graph. The three shifted groups convert a spatial entropy deficit into path divergence. |
| [14–17](arrow.pdf#page=14) | Paths, mixing, range one and local coordination | On a path the worst ambiguity is of order $1/k$. Removing the uniform floor can keep it constant. With conditionally independent site updates all graphs admit exact local inference. |
| [19–20](arrow.pdf#page=19) | Global parity probes | A projection with at most $k$ ordinary site reads leaves at most one dual completion of each extra parity mask. Equation (15) allows exponentially many frames on expanders. |
| [21–22](arrow.pdf#page=21) | Longer visible memory | Independence of overlapping diagonal tuples yields the exact divergence at every movie length. |
| [23–25](arrow.pdf#page=23) | Anonymous tables from a common batch | All single-table laws can agree while joint fluctuations identify the full movie pairs. Distinct tables computed on independent batches lose that information. |
| [26–27](arrow.pdf#page=26) | Explicit construction | The graph is chosen here. It has very large constant degree. The existence proof for arbitrary prescribed graphs is separate. |

## Reproduce the checks

From this directory, with pdfLaTeX and Python 3.10 or later, run

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error arrow.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error arrow.tex
python3 check.py > actual.txt
diff -u expected.txt actual.txt
python3 check_panels.py > actual-panels.txt
diff -u panels.txt actual-panels.txt
```

Both scripts use only the standard library. The [first output](expected.txt) covers direct transition sums, the nonuniform path estimator and a feasible dual score at four horizons, sparse matrix dependence probabilities, the parity path and the 96-bit experiment. The [second output](panels.txt) covers the coordination inequality, conditional parity biases, time windows, anonymous counts and spectral constants. Probability counts, finite-field calculations and reconstruction use integers or fractions. Entropy calculations and the transfer matrices use floating point. The small rational test for three-frame reconstruction enumerates sign lines to check the eigenvectors. The polynomial algorithm in the paper instead intersects eigenspaces.

**Review status.** Proposed proofs for independent review. There is no Lean formalization. Finite checks do not certify the universal quantifiers or establish priority. The search scope and connections to the earlier drafts are in [related.md](related.md).

Nicolas Breuillaud coordinates Kernel R. ChatGPT (OpenAI) developed the proposed results, wrote the paper and ran the checks.
