# Evaluation plan for the learned predictor

**Kernel R** · 2 January 2027

This is a development record in the project history. The architecture is exploratory. The earlier experiments used the original vocabulary and checkpoint. The new predictor and its interface were tried on original Lily runs with report indices 0 through 127. Those 128 cases count as development even though the predictor never fits a language target.

## Frozen comparison

- Fit all nine entries of one linear map by next-observation least squares on 100,000 transitions of an unrelated numeric process. Use seed 42, latent persistence 0.9 and the observation model in [predictor.py](predictor.py). Use the same matrix on every vocabulary row. At test time iterate predictions without any new input.
- Keep the interface in [transfer.py](transfer.py) fixed. It supplies the existing plastic field, log self-response and log share once. It does not evaluate the previous circuit's feedback or update. Keep the gain-three output convention of the previous capacity comparison. Also report unit gain.
- Use step **four** for both primary scores. The first is strict leadership in the first predicted component. The second requires a strict win on all twelve ordinary queries under the fixed output convention. Also report steps 0, 1, 2, 3, 8, 12, 16, 24, 32 and 64. Do not select a different step for each trial. Record declines as well as improvements.
- Control for reordered training targets with exactly the same observations and for a weakly persistent source with coefficient 0.1. Compare 32 training seeds 42 through 73 as a sensitivity check. Include a time-reversed training control. Report the full range of these results.
- Score the original 1,024 histories with both installed names. Distinguish the development subset. The primary transfer test uses the **16 new prefixes** in the frozen script, including new source, transfer and query-only texts. Retain all 1,024 new runs, including any that do not initially display the installed name at 100% on every query. Give the initially saturated subset separately. The vocabulary and checkpoint themselves are unchanged.
- The labels are assigned token indices. The test addresses target recovery and depends on a chosen input representation, a hand-specified sensor process and repeated prediction. It cannot establish factual accuracy, spontaneous acquisition of an architecture or a change to the original Transformer backbone.

This file and the two scripts are committed before running the predictor on the remaining original cases or any cases with the new prefixes. Any later analyses are marked separately.
