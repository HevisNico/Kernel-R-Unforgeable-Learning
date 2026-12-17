# What does it cost to recreate a system that remembers?

[Paper, 22 pages](memory.pdf) · [LaTeX](memory.tex) · [Prior work and dependencies](related.md) · [Finite checks](check.py) · [Recorded output](expected.txt)

A system starts at equilibrium. Permit moves that change at most $r$ bits and let it mix within each reachable component. How much information about the starting state survives? Does knowing this quantity at every radius say what it costs to generate a fresh state?

**For a uniform binary affine law the sum over all radii is exactly the optimal expected total number of reads. These are precisely the binary laws attaining equality.** The expected cost charges each output tree for its own probes of a common fair tape. The result concerns local access. A single shared computation, time to run the original dynamics, or physical dissipation would require different models.

## One example

Take three independent fair bits and output $(A,B,B,C,C,C)$. One-bit moves can change $A$. Two-bit moves can also change $B$. Three-bit moves connect the whole support.

| Radius | Information surviving at equilibrium | Bits |
| --- | --- | ---: |
| 0 | All three | 3 |
| 1 | $B,C$ | 2 |
| 2 | $C$ | 1 |
| 3 and above | None | 0 |

The sum is six reads. Giving the sampler one bit for free can cut this to three reads. Every optimal one-bit answer identifies $C$. Giving $C$ and then $B$ leaves one read. The same ordered list is optimal at all budgets even among nonlinear disclosures.

## Results and reading guide

For a law $\mu$ on $n$ bits, write $L_r$ for the connected component in its support under moves of radius at most $r$. Write $h_r=H(L_r)$ in bits and $\mathcal M=\sum_{r=0}^{n-1}h_r$. This is Sattath's ultrametric entropy for the single-linkage hierarchy. The [literature notes](related.md) explain what is inherited.

| Pages | Claim | Main argument |
| --- | --- | --- |
| [2–6](memory.pdf#page=2) | Every binary law pays at least $\mathcal M+2\min_\nu W_1(\mu,\nu)$, over uniform affine laws $\nu$ with Hamming cost. Equality with $\mathcal M$ characterizes those laws. | Charge all radii to the same tape flips. Approximate each tree by a parity using the difference between expected reads and influence. |
| [6–8](memory.pdf#page=6) | For affine targets the optimum equals the minimum total weight of a basis. For even subgraphs it equals minimum cycle basis length. | Greedy selection simultaneously saturates every radius. Prices give a comparison of all output loads. |
| [9, 14–15](memory.pdf#page=9) | A budget of $b$ bits of mutual information leaves optimal exact cost $F_C(b)=\sum_r(h_r-b)_+$. At a strict gap every optimal fixed-size message identifies the same quotient. | Reveal the heaviest coefficients first. Prefix probabilities give a bound valid at all adaptive stopping times. |
| [10–13](memory.pdf#page=10) | With at most $2^s$ messages and joint overlap $\beta$, put $u=s+\log_2(1/\beta)$. The optimum lies between $\beta\ln(2)F_C(u)$ and $F_C(\lfloor u\rfloor)$. | Extend labels harmonically from the successful tapes and charge their changes along return excursions. Equation (11) also permits Hamming distortion. |
| [16–17](memory.pdf#page=16) | Two full-support laws agree on the entire memory curve, probability multiset and all projections of linear size up to a constant. Costs are linear and quadratic even at TV error $1/4$. | Mix uniform noise into two affine spaces and retain a common sublaw for the lower bound. |
| [18–21](memory.pdf#page=18) | Applications to local changes of coordinates, partial tables of real runs and connected training orders. | The table result and its example are self-contained. The training application uses explicit assumptions from the companion paper. |

The measure uses a law and its support. A finite sample of traces need not determine either one. No algorithm for discovering the hierarchy from short runs is assumed. The minimum basis characterization may require an exponential scan.

## What to check first

1. **Rigidity on page 5.** The smaller child deficit controls the approximation on both branches. The passage to countable tapes uses Fatou's lemma in the direction stated there.
2. **The success restriction on pages 11–12.** The input starts uniform conditional on success. Its return kernel is stationary for that same distribution. The occupation measure includes all intervening failures. Check the normalization by the mass of success, and the endpoints in the $2b$ loss.
3. **The two budgets on pages 9 and 13.** The exact result uses mutual information. The approximation result uses message alphabet size and joint overlap with the correct message marginal. An independent interpolation coin is allowed for the former.
4. **The extra directions on pages 19–20.** Restriction of the column space loses $r$ dimensions. At most $r$ real pivots were missed. The sharp example only assumes a partial table.

## Reproduction

Run these commands from this directory. The manuscript is standalone. It uses pdfLaTeX, Palatino, TikZ and the packages listed in the preamble. The checks use Python 3.10 or later and its standard library.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error memory.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error memory.tex
python3 check.py > actual.txt
diff -u expected.txt actual.txt
```

The checks compare graph searches with optimization over independent sets in 3,289 binary subspaces. They also enumerate Boolean trees via optimal subproblems, small vector maps, affine targets and partitions. The first-return kernel is computed by rational linear systems on all 255 nonempty subsets of the three-bit cube. Entropies and logarithms use floating point with the tolerances in the script. The partial-table example checks all 32,385 pairs of nonzero parity masks. The small mixture illustrates the probability and geometry calculations. The asymptotic construction uses a probabilistic existence proof.

**Review status.** These are proposed proofs. The finite computations do not certify the general claims. Independent review is pending. There is no Lean formalization.

Nicolas Breuillaud coordinates Kernel R. ChatGPT (OpenAI) developed the proposed results, wrote the draft and ran the checks.
