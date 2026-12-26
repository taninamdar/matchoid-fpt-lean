# What is formalized

This file maps the manuscript to the Lean development (checked against the manuscript version
of December 26, 2026). Everything builds with `lake build`, has no `sorry`, and uses only
`propext`, `Classical.choice` and `Quot.sound`.

The definitions used by the advertised statements live in `MatchoidFPT/Defs.lean`, whose text
is repeated verbatim in `Challenge.lean`; the other modules keep the lemmas. Numbering follows
the manuscript (Theorem 1.1; Section 4 "Constructing candidate sets"; Lemma 5.1; Section 6).

## Section 4: candidate sets (`Rep`, `Peel`)

| Paper | Lean name | File |
|---|---|---|
| Flat of `𝕄` (flat of some `M_a`, or at most one element) | `IsFlatM` | Cand.lean |
| Def 3.2 (`q`-candidate set for `(D, w)`) | `IsCand` | Cand.lean |
| "`y` fails for `B`" | `Fails` | Cand.lean |
| Obs 3.1 (`K(B)` is a union of `≤ (t+1)|B|` flats; `x ∉ K(B)` iff `B + x` feasible) | `Kflats`, `Kflats_card`, `not_mem_K_iff` | Cand.lean |
| Lemma 4.7(i), (ii) (extending feasible sets, counting argument) | `extend_i`, `extend_ii` | Cand.lean |
| Alg 1 `Rep(D, w)` with `Peel(C, x)` (flats listed by descriptors `{y}` and `cl_a(I)`) | `Desc`, `descs`, `cond`, `peel`, `repF`, `rep'` | CandRep.lean |
| Lemma 4.6 (it suffices to use flats `{y}` and `cl_a(I)`, `I ⊆ Y` independent, `|I| ≤ k`) | `generated` | CandRep.lean |
| Lemma 4.2 (`Rep(D, w)` is a `q`-candidate set) | `rep_isCand` | CandRep.lean |
| Order of the chosen elements, each with the test it passed | `Chain`, `rep_chain` | CandRep.lean |
| Lemma 4.3 (certificate: at most `1 + ⌈q ln m⌉` flats) | `peel_true`, `cert_len` | CandRep.lean, CandSize.lean |
| Lemma 4.4 (potential; `ψ = d - Φ`, singleton matroids of `𝕄⁺` as the term `k·[|S| = 1]`) | `rk`, `psi`, `psi_le`, `psi_lt` | CandSize.lean |
| Lemma 4.5 (`|Rep(D, w)| ≤ (dq + 2)^{2d}`, `d = (t+1)k`) | `chain_bound`, `real_size`, `rep'_card_le` | CandSize.lean |
| Lemma 4.1 (queries of `Rep`) | `condC`, `peelC`, `repC'`, `repC'_val`, `repC'_cost` | CandCost.lean |

`rep'_card_le` assumes loopless matroids of rank at most `k ≥ 1`, a `t`-matchoid and `q ≥ 1`.
`repC'_cost`: if the output has at most `m` elements, `Rep(D, w)` uses at most
`m · |D| · peelBound(m)` independence queries and no LP, where
`peelBound(m) = m · descBound(m) · (m + 2)` and `descBound(m) = m + t m (m+1)^k` bounds the number
of descriptors (paper: `((t+1)(m+1))^{k+1}`). One condition check costs `|Y| + 2` queries (paper:
the same count, `((t+1)(m+1))^{k+3}` in total per check).

## Theorem 1.1 (exact size `k`, no restarts), Sections 5-6

| Paper | Lean name | File |
|---|---|---|
| Lemma 5.1 (`q ≥ dν + h`, `Q(1-δ)^ν < 1`) | `qParam`, `nuParam`, `params` | Params.lean |
| Reserve set `C₀ = Rep(U_∅, 0)` in `𝕄_{∅,k}` | `reserve` | Exact.lean |
| Alg 2 `Search(A)` with `Fill`: domain `D_i`, candidates `Rep(D_i, w)` in `𝕄_{A,s}`, blank branch, leaf completion `A ∪ R ∪ Y`, `Y ⊆ C₀ \ A`, `|Y| ≤ s` | `xdomain`, `xcand`, `xfill`, `xleaves`, `xsearch` | Exact.lean |
| Guesses `A ⊆ C₀`, `|A| ≤ k`, and the output | `guesses`, `xexamined`, `xalgorithm` | Exact.lean |
| `B_{i,j}` (Lemma 6.2) and `μ_{i,j}[y] ≤ φ_{i,j}(y)` | `shadowB`, `shadowB_spec`, `shadow_prob_le` | Exact.lean |
| Lemma 6.4 (good branch, via Lemma 4.7(ii)) | `PupdX`, `branchX` | Exact.lean |
| Invariant (I) (the paper merged (I) and (I') into one) | `EntryInvX`, `invX` | Exact.lean |
| Lemma 6.5 (progress; `progress_paper` is the paper's form `(1-1/e-1/(2λ))(1-η)g(O)`) | `IsFinalX.progressX`, `IsFinalX.progress_paper` | ExactAnalysis.lean |
| Lemma 6.2(ii), Cor 6.3 (`Pr[H infeasible] ≤ sδ`) | `IsFinalX.bad_prob`, `IsFinalX.infeasible_prob` | ExactAnalysis.lean |
| Lemma 6.6 (outcome; `P₀` = `Kset`, `P'` = `Qof`, `Z` = `markedSet`): `g(P) ≤ 4λ² E[g(R)]` | `outcome_bound` | Outcome.lean |
| Lemma 6.7 (completion via `C₀`, Lemma 4.7(i) with `ν = 1`) | `swap_step`, `swap_many`, `completion` | Complete.lean |
| Thm 1.1 | `theorem_1_1` | ExactMain.lean |
| Thm 1.1 with running time | `xalgorithmC`, `xalgorithmC_val`, `xsearchC_cost`, `theorem_1_1_time` | ExactCost.lean |

`theorem_1_1`: for nonnegative submodular `f`, a `t`-matchoid, `1 ≤ k`, `0 < ε < 1`,
`λ = ⌈4/ε⌉` and `q = qParam t k λ = ⌈(13d²/δ) ln(d/δ)⌉` with `d = (t+1)k`, `δ = 1/(4kλ³)`, and every
feasible `S*` with `|S*| = k`, the algorithm `xalgorithm f q k λ` returns a feasible `S` with
`|S| = k` and `f(S) ≥ (1 - 1/e - ε) f(S*)`. (The old version needed `t ≥ 1`; this one does not.)
`δ`, `ν = nuParam t k λ` and `h = kλ + k + λ` appear only in the proof.

`theorem_1_1_time` (cost model below): with `n = |E|`, `Q = ((t+1)kq + 2)^{2(t+1)k}` (bound on
every candidate set and on `|C₀|`), `G = (Q+1)^k` (guesses) and `P = (Q+2)^{kλ}` (nodes of one
search tree), at most
`tn + Q·n·peelBound(Q) + G·tn + G (tn + P·nodeQX) + G P λ^k G` queries, where
`nodeQX = 2nλ^k + Q·n·peelBound(Q) + λ^k (Q+1)^k t n`, and **no linear programs**.
Paper: tree `≤ 2(Q+1)^{kλ}` nodes; Lean uses the slightly larger `(Q+2)^{kλ}`.

Deviations from the paper:
* `Rep` in `𝕄_{A,s}` is run with the rank bound `s` (the residual matroids have rank at most
  `s`), so its descriptors have `|I| ≤ s`; the size bound is monotone in the rank, so `Q` with
  `k` bounds it.
* Lemma 4.7 is stated for sets `B` of size at most `k` (paper: `k - 1`), with `q ≥ (t+1)kν + h`,
  which is what Lemma 5.1 gives. As in the current paper, `X` is any set with `x ∉ X` (not
  necessarily inside `D`). Part (ii) is stated for a uniformly random outcome over a finite
  nonempty index set `Ω` (paper: any distribution with finite support); the algorithm only uses
  the uniform case.
* The weights are averages over all `λ^s` outcomes (`2λ^s ≤ 2λ^k` value queries per element;
  paper: `2λ^{s-1}`, averaging only over `(J_a)_{a≠i}`). Same value, same asymptotic bound.
* The analysis keeps the old quantity `μ_{i,j}[y]` (probability that the trace of `B_{i,j}`
  blocks `y`) in `PupdX`; `shadow_prob_le` shows `μ_{i,j}[y] ≤ φ_{i,j}(y)`, the paper's failure
  probability, so the branch from Lemma 4.7(ii) satisfies it.
* `Search(A)` is run only on the guesses (tested for feasibility); the final filter "feasible
  of size `k`" is free because every examined set already is (`xexamined_spec`); a leaf test is
  bounded by `tn` queries (paper: `O(tk)`).
* `Peel` chooses the first qualifying descriptor in a fixed order (the paper allows any).
* The monotone and at-most-`k` corollaries are not stated separately in Lean.

## Earlier versions (still compiled; some lemmas are reused by the files above)

The `(d,δ)`-representative sets (OnlineRep, LayeredRep, LPs), the restart-based Theorem 1.2
and the old Theorem 1.3 (all removed from the paper) remain in the project; the numbering in
this table is the old one. The previous version of the files above (restart-free algorithm with
LayeredRep candidates, `d = tk`) is saved in `lean/backups/before-candidate-sets/` (full
tarball).

| Paper | Lean name | File |
|---|---|---|
| Lemma 2.3 (one matroid) | `exists_indep_closure_eq_inter` | MatroidFacts.lean |
| Lemma 2.5 (i)+(ii) | `marginal_lemma` | Prob.lean |
| Obs 2.2, residual matchoid | `feasible_insert_iff`, `residual`, `residual_feasible_iff` | Residual.lean |
| Lemma 3.1 (OnlineRep is representative) | `rep_isRep` | RepSet.lean |
| Lemma 3.3 (chain lemma) | `chained_card_le` | RepSet.lean |
| Thm 1.1 (size bound, combinatorial part) | `rep_card_le`, `exists_small_rep` | RepSet.lean |
| Lemma 3.7 (LayeredRep) | `layered_spec`, `layered_card_le` | RepSet.lean |
| Alg 3 Search/Fill | `fill`, `searchAux` | Search.lean |
| Lemma 5.2(i), 5.6 | `shadow_valid`, `branch_exists` | Search.lean |
| Obs 5.1, Lemma 5.3(b), 5.2(ii), Cor 5.4, Lemma 5.5(b) | `expect_upd`, `IsFinal.progress`, `IsFinal.bad_prob`, `IsFinal.infeasible_prob`, `IsFinal.extract` | Analysis.lean |
| old Thm 1.2 (restarts) | `theorem_1_2` | Main.lean |
| Alg 4 BlankSearch/BlankFill | `mfill`, `msearch` | NoRestart.lean |
| Lemma 6.1 (setting (i)) | `branchM` | NoRestart.lean |
| Lemma 5.3(a), 5.5(a), Cor 5.4 under (I') | `IsFinalM.progressM`, `IsFinalM.extractM`, `IsFinalM.infeasible_prob` | NoRestartMono.lean |
| old Thm 1.3(i) | `theorem_1_3_mono` | NoRestartMono.lean |
| Pruned shadow, Lemma 6.4(i)(ii) | `pshadow`, `pinv`, `pdist_valid` | NoRestartAtMost.lean |
| Lemma 6.1 (setting (ii), blank branch) | `branchB` | NoRestartAtMost.lean |
| Lemma 6.4(iii), 6.5, 6.6 | `IsFinalB.prune_prob`, `IsFinalB.progressB`, `IsFinalB.prune_bound`, `IsFinalB.feasible_sdiff` | NoRestartAtMostAnalysis.lean |
| old Thm 1.3(ii) | `theorem_1_3_atMost` | NoRestartAtMostAnalysis.lean |
| Cost model (counted programs, tally of queries / LPs / LP size) | `Tally`, `Counted`, `Counted.lp` | Cost.lean |
| Lemma 3.4 (one matroid), OnlineRep test as one LP over one-component columns | `exists_gen`, `cands`, `cols`, `keep_iff_lp` | RepLP.lean |
| Thm 1.1 running time (OnlineRep) | `repC`, `repC_val`, `repC_cost` | RepCost.lean |
| Lemma 3.7 running time (LayeredRep) | `layeredC`, `layeredC_val`, `layeredC_cost` | RepCost.lean |
| old Thm 1.2 with running time | `algorithmC`, `algorithmC_val`, `searchAuxC_cost`, `theorem_1_2_time` | SearchCost.lean |
| old Thm 1.3(i), (ii) with running time | `msearchC_cost`, `theorem_1_3_mono_time`, `theorem_1_3_atMost_time` | NoRestartCost.lean |

## Running time (added Dec 26)

Cost model (user's choice): every oracle call costs 1 (a value query `f(S)` or an independence
query "is `S` independent in `M_a`"). The algorithms are rewritten as counted programs
(`Counted β` = a value plus a tally). For each one we prove that its value equals the verified
definition (`repC_val`, `layeredC_val`, `algorithmC_val`, `algorithmMonoC_val`,
`algorithmAtMostC_val`), and we bound three numbers: queries, linear programs solved, and the
largest LP (variables + constraints). Solving an LP is a primitive (`Counted.lp`, cost one LP);
its correctness is not verified, and all other computation is free.

* OnlineRep: the test `val(C,x) > δ/d` is one LP whose columns are the one-component candidates
  `(a, Z)` with `Z ⊆ C`, `|Z| ≤ κ` (plus the empty profile), filtered by independence and by not
  blocking `x`; `keep_iff_lp` proves the LP answers the test. Cost (`repC_cost`): at most
  `|D| (2 + H)(1 + tH(H+1)^κ)` queries and `|D|` LPs of size at most `1 + tH(H+1)^κ + H`,
  where `H` bounds the output size.
* Residual matchoid: given `U_A` (computed with at most `tn` queries, only the matroids that
  contain `x` are tested), a query in `𝕄_{A,s}` costs one query in `𝕄` (`resOracle`).
  Membership in ground sets is free (part of the input, and `U_A` for the residual).
* Weights: `w(x)` costs `2λ^s` value queries (`weightC`). Feasibility tests use only the matroids
  meeting the set (`feasC`, at most `t|S|` queries).
* Thm 1.2 (`theorem_1_2_time`): with `h = (4tk²λ²+1)^{tk}`, at most
  `2^k ((h+1)^{λ+1})^{k²} (nodeQ + λ^k (tn+1))` queries, at most `2^k ((h+1)^{λ+1})^{k²} n` LPs,
  each of size at most `1 + th(h+1)^k + h`; `nodeQ = n(t + 2λ^k + (2+h)(1+th(h+1)^k)) + λ^k t n`.
  The paper's tree bound is `(2h)^{λk²+1}`; ours is of the same form.
* Thm 1.3 (`theorem_1_3_mono_time`, `theorem_1_3_atMost_time`): `((k+λ)h+2)^{kλ}` nodes
  (paper: `2((k+λ)h+1)^{kλ}`), per node `n·2λ^k` value queries for the weights and the cost of
  LayeredRep, `λ^k 2^k t n` queries at a leaf; part (ii) pays this `k` times (one BlankSearch
  per size).
* Simplifications in the counts: a leaf feasibility test is bounded by `tn` (not `tk`);
  `U_A` is recomputed at every node of `Search`; the weights are tabulated on `D` and the sort
  reads them only there (`sortByWeight_congr` proves the sort depends only on `w` on `D`).

## Where the formal statements differ from the paper

* Running times are formalized in the query model above (see the previous section). The LP
  solver and the bit complexity of the arithmetic are outside the model.
* Procedures return the set of examined solutions; the algorithm outputs one of maximum value
  among those that are feasible (of size `k` for Thm 1.2 and 1.3(i)).
* `t ≥ 1` and `0 < ε < 1` are assumed. New Thm 1.2: `λ = ⌈4/ε⌉`, `d = tk`, `δ = 1/(4kλ³)` as in the paper. Old versions: `λ = ⌈2/ε⌉`, `δ = 1/(4kλ²)`.
* Constants inside the proofs: Thm 1.3(i) proves `1 - 1/e - 1/λ` (paper: `3/(4λ)`),
  Thm 1.3(ii) proves `1 - 1/e - 2/λ` (paper: `7/(4λ)`); both are at most `ε`.
* Thm 1.3(i) assumes `f` monotone with `f(∅) ≥ 0`; Thm 1.3(ii) assumes `f ≥ 0` and that `O` has
  maximum value among feasible sets of size at most `k` (the paper's OPT).
