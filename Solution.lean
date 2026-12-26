module

public import MatchoidFPT

@[expose] public section

/-!
# Proved solution

The two theorems below have exactly the statements of `Challenge.lean`; `lake comparator`
checks this. They are the theorems `Matchoid.theorem_1_1` (module `MatchoidFPT.ExactMain`) and
`Matchoid.theorem_1_1_time` (module `MatchoidFPT.ExactCost`) of the library.
-/

namespace MatchoidFPT

open Finset Classical

noncomputable section

section MainTheorem

universe u

variable {α : Type u} [Fintype α] {l : ℕ} {MM : Matchoid α l} {f : Finset α → ℝ}

/-- **Theorem 1.1 (approximation).** Let `f` be a nonnegative submodular function and `MM` a
`t`-matchoid, let `k ≥ 1`, `0 < ε < 1` and `λ = ⌈4/ε⌉`. Then for every feasible set `O` of size
`k`, the algorithm (run with the parameter `q = qParam t k λ` of Lemma 5.1) returns a feasible set
`S` of size `k` with `f(S) ≥ (1 - 1/e - ε) f(O)`. -/
theorem theorem_1_1 (hf : Submodular f) (hf0 : ∀ S, 0 ≤ f S) {t k : ℕ}
    (ht : MM.FreqLe' t) (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (lam : ℕ) (hlam : lam = ⌈4 / ε⌉₊) [NeZero lam] (O : Finset α) (hO : MM.Feasible O)
    (hOk : O.card = k) :
    ∃ S, MM.xalgorithm f (Matchoid.qParam t k lam) k lam = some S ∧
      MM.Feasible S ∧ S.card = k ∧ (1 - Real.exp (-1) - ε) * f O ≤ f S := by
  exact Matchoid.theorem_1_1 hf hf0 ht hk hε0 hε1 lam hlam O hO hOk

/-- **Theorem 1.1 (running time).** Under the same hypotheses, the counted version of the
algorithm returns such a set, makes at most the stated number of oracle queries (with
`n = |α|`, `Q = ((t+1)kq + 2)^{2(t+1)k}` the size bound of the candidate sets, `G = (Q+1)^k` and
`P = (Q+2)^{kλ}`), and solves no linear programs. With `λ = ⌈4/ε⌉` and `q` as in Lemma 5.1 the
bound is `n · 2^{O((tk²/ε) log(tk/ε))}`. -/
theorem theorem_1_1_time (hf : Submodular f) (hf0 : ∀ S, 0 ≤ f S) {t k : ℕ}
    (ht : MM.FreqLe' t) (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (lam : ℕ) (hlam : lam = ⌈4 / ε⌉₊) [NeZero lam] (O : Finset α) (hO : MM.Feasible O)
    (hOk : O.card = k) :
    let n := Fintype.card α
    let q := Matchoid.qParam t k lam
    let Q := Matchoid.candSize t k q
    let G := (Q + 1) ^ k
    let P := (Q + 2) ^ (k * lam)
    let alg := MM.xalgorithmC f q k lam
    ∃ S, alg.val = some S ∧ MM.Feasible S ∧ S.card = k ∧
      (1 - Real.exp (-1) - ε) * f O ≤ f S ∧
      alg.cost.q ≤ n * t + Q * (n * Matchoid.peelBound t k Q) + G * (t * n) +
        G * (n * t + P * Matchoid.nodeQX n t k lam q Q) + G * (P * (lam ^ k * G)) ∧
      alg.cost.lp = 0 ∧ alg.cost.sz = 0 := by
  exact Matchoid.theorem_1_1_time hf hf0 ht hk hε0 hε1 lam hlam O hO hOk

end MainTheorem

end

end MatchoidFPT
