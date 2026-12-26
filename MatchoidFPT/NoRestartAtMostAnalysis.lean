module

public import MatchoidFPT.NoRestartAtMost

@[expose] public section

namespace MatchoidFPT

/-!
# Theorem 1.3(ii): nonnegative objectives, solutions of size at most `k`, without restarts

The final state of the good branch of `BlankSearch(s)` with blank tickets
(`Matchoid.IsFinalB`):

* `IsFinalB.progressB`: Lemma 6.5, `E[g(R)] ≥ (1 - (λ/(λ+1))^λ)(1 - η) g(O)`.
* `IsFinalB.prune_bound`: Lemma 6.4(iii) and Lemma 6.6, `E[g(R \ P)] ≥ E[g(R)] - sδ·OPT`.
* `IsFinalB.feasible_sdiff`: `R \ P ⊆ Ĥ` is feasible.
* `Matchoid.theorem_1_3_atMost`: Theorem 1.3(ii).
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} [Fintype α] {l : ℕ}

section Expect

variable {s lam : ℕ} [NeZero lam]

/-- The coordinate `J_i` is independent of a function of the other coordinates. -/
lemma expect_indep (i : Fin s) (φ : Fin lam → ℝ) (G : (Fin s → Fin lam) → ℝ)
    (hG : ∀ J v, G (Function.update J i v) = G J) :
    expect (fun J => φ (J i) * G J) = expect (fun J => φ (J i)) * expect G := by
  have key : ∀ H : (Fin s → Fin lam) → ℝ, (∀ J v, H (Function.update J i v) = H J) →
      expect (fun J => φ (J i) * H J) = ∑ v, 1 / (lam : ℝ) * φ v * expect H := by
    intro H hH
    have e : (fun J => φ (J i) * H J) =
        fun J => ∑ v : Fin lam, if J i = v then φ v * H J else 0 := by
      funext J
      rw [sum_ite_eq]
      simp
    rw [e, expect_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [expect_coord i v (fun J => φ v * H J) (fun J w => by rw [hH])]
    have : expect (fun J => φ v * H J) = φ v * expect H := by
      rw [expect_eq_sum_mul, expect_eq_sum_mul, mul_sum]
      exact sum_congr rfl fun J _ => by ring
    rw [this]; ring
  have h1 := key G hG
  have h2 := key (fun _ => 1) (fun _ _ => rfl)
  simp only [mul_one, expect_const] at h2
  rw [h1, h2, sum_mul]

lemma exists_ge_expect [NeZero s] (X : (Fin s → Fin lam) → ℝ) : ∃ J, expect X ≤ X J := by
  by_contra h
  push Not at h
  have hlt : ∑ J, X J < ∑ _J : Fin s → Fin lam, expect X :=
    sum_lt_sum_of_nonempty univ_nonempty fun J _ => h J
  rw [sum_const, card_univ, nsmul_eq_mul, card_outcomes] at hlt
  have hpos := lam_pow_pos (s := s) (lam := lam)
  have : (lam : ℝ) ^ s * expect X = ∑ J, X J := by unfold expect; field_simp
  linarith

end Expect

lemma Rset_card_le {s lam : ℕ} (σ : Fin s → Fin lam → Option α) (J : Fin s → Fin lam) :
    (Rset σ J).card ≤ s := by
  refine card_biUnion_le.trans ?_
  calc ∑ b : Fin s, ((σ b (J b)).toFinset).card ≤ ∑ _b : Fin s, 1 :=
        sum_le_sum fun b _ => by cases σ b (J b) <;> simp
    _ = s := by simp

section Final

variable {s lam : ℕ} [NeZero s] [NeZero lam] {MM : Matchoid α l} {f : Finset α → ℝ} {d : ℕ}
  {δ : ℝ} {o : Fin s → α} {τ : Fin s → Fin lam → Option α}

variable (MM f d δ) in
/-- The final state `τ` of the good branch of `BlankSearch(s)` in setting (ii). -/
def IsFinalB (o : Fin s → α) (τ : Fin s → Fin lam → Option α) : Prop :=
  pre τ (s * lam) = τ ∧ ∀ n < s * lam, MM.PupdB f d δ o τ n

lemma IsFinalB.ent (hF : MM.IsFinalB f d δ o τ) : MM.EntryInv o τ := invB MM f d δ hF.1 hF.2

lemma EntryInv.slot_o (hent : MM.EntryInv o τ) (ho_inj : Function.Injective o) {a i : Fin s}
    {j : Fin lam} (h : τ a j = some (o i)) : a = i := by
  rcases (hent a j (o i) h).2 with he | ⟨hO, -⟩
  · exact (ho_inj he).symm
  · exact absurd rfl (hO i)

lemma pre_succ_none {n : ℕ} (hn : n < s * lam) (hτ : τ (slotOf n) (roundOf s n) = none) :
    pre τ (n + 1) = pre τ n := by
  have hidx := idx_slot_round (lam := lam) (s := s) hn
  funext i' j'
  simp only [pre]
  split_ifs with h1 h2 h2
  · rfl
  · have : j'.val * s + i'.val = n := by omega
    rw [← hidx] at this
    obtain ⟨rfl, rfl⟩ := idx_inj this
    exact hτ
  · omega
  · rfl

/-- One round of **Lemma 6.5**: `λ (V_{r+1} - V_r) ≥ (1 - η) g(O) - V_{r+1}`. -/
lemma IsFinalB.round (hF : MM.IsFinalB f d δ o τ) (hf : Submodular f) (hf0 : ∀ S, 0 ≤ f S)
    (ho_inj : Function.Injective o) {r : ℕ} (hr : r < lam) :
    (1 - 1 / lam) * f (univ.image o) - Vn f ∅ τ ((r + 1) * s) ≤
      lam * (Vn f ∅ τ ((r + 1) * s) - Vn f ∅ τ (r * s)) := by
  have hl : (0 : ℝ) < lam := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne lam)
  have hent := hF.ent
  set O := univ.image o
  set N := (r + 1) * s
  set R' := fun J => Rset (pre τ N) J
  -- `F_i(v) = 1` iff ticket `v` of slot `i` holds `o_i` at the end of round `r`
  set F : Fin s → Fin lam → ℝ := fun i v => if pre τ N i v = some (o i) then 1 else 0
  set p : Fin s → ℝ := fun i => expect fun J => F i (J i)
  have hp : ∀ i, 0 ≤ 1 - p i ∧ 1 - p i ≤ 1 := by
    intro i
    have h0 : 0 ≤ p i := expect_nonneg fun J => by simp only [F]; split_ifs <;> norm_num
    have h1 : p i ≤ 1 := by
      have : p i ≤ expect (fun (_ : Fin s → Fin lam) => (1 : ℝ)) :=
        expect_mono fun J => by simp only [F]; split_ifs <;> norm_num
      rwa [expect_const] at this
    constructor <;> linarith
  have htel : Vn f ∅ τ N - Vn f ∅ τ (r * s) =
      ∑ i : Fin s, (Vn f ∅ τ (r * s + i.val + 1) - Vn f ∅ τ (r * s + i.val)) := by
    rw [Fin.sum_univ_eq_sum_range (fun m => Vn f ∅ τ (r * s + m + 1) - Vn f ∅ τ (r * s + m))]
    have := sum_range_sub (fun m => Vn f ∅ τ (r * s + m)) s
    simp only [← add_assoc, add_zero] at this
    rw [this]
    simp only [N]; ring_nf
  -- the claim `Δ_i ≥ η (1 - p_i) w(o_i)` and the bound on the `i`-th term
  have hstep : ∀ i : Fin s, expect (fun J => marginal f (o i) (∅ ∪ R' J)) ≤
      lam * (Vn f ∅ τ (r * s + i.val + 1) - Vn f ∅ τ (r * s + i.val)) := by
    intro i
    set n := r * s + i.val
    have hn : n < s * lam := by
      have := idx_lt i (⟨r, hr⟩ : Fin lam); simpa [n, mul_comm] using this
    obtain ⟨e1, -⟩ := slot_round_of_idx (s := s) i (⟨r, hr⟩ : Fin lam)
    have e1' : slotOf (s := s) n = i := by simpa [n] using e1
    set w := weight f ∅ (pre τ n) i (o i)
    have hnN : n < N := by simp only [n, N]; nlinarith [i.isLt]
    -- the `i`-th term
    have hterm : expect (fun J => marginal f (o i) (∅ ∪ R' J)) ≤ (1 - p i) * w := by
      have hpt : ∀ J, marginal f (o i) (∅ ∪ R' J) ≤
          (1 - F i (J i)) * marginal f (o i) (∅ ∪ Rminus (pre τ n) i J) := by
        intro J
        by_cases hFi : pre τ N i (J i) = some (o i)
        · have hmem : o i ∈ ∅ ∪ R' J := by
            rw [empty_union]; exact mem_Rset.mpr ⟨i, hFi⟩
          have h0 : marginal f (o i) (∅ ∪ R' J) = 0 := by
            unfold marginal; rw [insert_eq_of_mem hmem, sub_self]
          rw [h0]; simp [F, hFi]
        · have hnot : o i ∉ ∅ ∪ R' J := by
            rw [empty_union]
            intro hm
            obtain ⟨a, ha⟩ := mem_Rset.mp hm
            have := hent.slot_o ho_inj (pre_some ha)
            subst this
            exact hFi ha
          have hsub : ∅ ∪ Rminus (pre τ n) i J ⊆ ∅ ∪ R' J :=
            union_subset_union (subset_refl _) (Rminus_subset_pre hnN.le i J)
          simp only [F, if_neg hFi, sub_zero, one_mul]
          exact marginal_antitone hf hsub hnot
      calc expect (fun J => marginal f (o i) (∅ ∪ R' J))
          ≤ expect (fun J => (1 - F i (J i)) * marginal f (o i) (∅ ∪ Rminus (pre τ n) i J)) :=
            expect_mono hpt
        _ = expect (fun J => 1 - F i (J i)) *
              expect (fun J => marginal f (o i) (∅ ∪ Rminus (pre τ n) i J)) :=
            expect_indep i (fun v => 1 - F i v) _ (fun J v => by rw [Rminus_update])
        _ = (1 - p i) * w := by
            rw [expect_sub, expect_const]; rfl
    -- the increase `Δ_i`
    have hΔ : (1 - p i) * w ≤
        lam * (Vn f ∅ τ (n + 1) - Vn f ∅ τ n) := by
      rcases hF.2 n hn with ⟨hnone, hneg⟩ | ⟨y, hy, -, -, hw0, hw, -, -⟩
      · have hV : Vn f ∅ τ (n + 1) = Vn f ∅ τ n := by unfold Vn; rw [pre_succ_none hn hnone]
        rw [hV, sub_self, mul_zero]
        rw [e1'] at hneg
        exact mul_nonpos_of_nonneg_of_nonpos (hp i).1 hneg.le
      · rw [Vn_succ_gen hn hy, e1']
        rw [e1'] at hw hw0
        rw [← mul_assoc, mul_one_div_cancel hl.ne', one_mul]
        calc (1 - p i) * w ≤ 1 * w := mul_le_mul_of_nonneg_right (hp i).2 hw0
          _ = w := one_mul w
          _ ≤ _ := hw
    exact hterm.trans hΔ
  have hsum : expect (fun J => ∑ i : Fin s, marginal f (o i) (∅ ∪ R' J)) ≤
      lam * (Vn f ∅ τ N - Vn f ∅ τ (r * s)) := by
    rw [htel, expect_sum, mul_sum]
    exact sum_le_sum fun i _ => hstep i
  have hle : expect (fun J => f (O ∪ R' J)) - Vn f ∅ τ N ≤
      expect (fun J => ∑ i : Fin s, marginal f (o i) (∅ ∪ R' J)) := by
    unfold Vn
    rw [← expect_sub]
    refine expect_mono fun J => ?_
    have h := le_add_sum_marginal hf (∅ ∪ R' J) (univ.image o)
    rw [sum_image (fun a _ b _ h => ho_inj h)] at h
    have e : (∅ ∪ R' J) ∪ univ.image o = O ∪ R' J := by
      ext x; simp only [mem_union, O]; tauto
    rw [e] at h
    simp only [R'] at h ⊢
    linarith
  -- Lemma 2.5(i) for `S ↦ g(O ∪ S)` on the elements outside `O`
  have hlemma : (1 - 1 / lam) * f O ≤ expect (fun J => f (O ∪ R' J)) := by
    have hπ : ∀ x ∈ (univ : Finset α), (0 : ℝ) ≤ inclProb (fun _ => 1 / (lam : ℝ) ^ s)
        (fun J => R' J \ O) x ∧
        inclProb (fun _ => 1 / (lam : ℝ) ^ s) (fun J => R' J \ O) x ≤ 1 / lam := by
      intro x _
      refine ⟨sum_nonneg fun J _ => by split_ifs <;> positivity, ?_⟩
      rw [inclProb_uniform]
      by_cases hx : ∃ a j0, pre τ N a j0 = some x ∧ x ∉ O
      · obtain ⟨a, j0, ha, hxO⟩ := hx
        have hu : ∀ a' j', pre τ N a' j' = some x → a' = a ∧ j' = j0 := by
          intro a' j' h'
          rcases (hent a j0 x (pre_some ha)).2 with he | ⟨-, hu⟩
          · exact absurd (he ▸ mem_image_of_mem o (mem_univ a)) hxO
          · exact hu a' j' (pre_some h')
        have hle' : (fun J => if x ∈ R' J \ O then (1 : ℝ) else 0) ≤
            fun J => if J a = j0 then (1 : ℝ) else 0 := by
          intro J
          by_cases hm : x ∈ R' J \ O
          · obtain ⟨a', ha'⟩ := mem_Rset.mp (mem_sdiff.mp hm).1
            obtain ⟨rfl, h2⟩ := hu a' (J a') ha'
            simp [hm, h2]
          · simp only [if_neg hm]; split_ifs <;> norm_num
        calc expect (fun J => if x ∈ R' J \ O then (1 : ℝ) else 0)
            ≤ expect (fun J => if J a = j0 then (1 : ℝ) else 0) := expect_mono hle'
          _ = 1 / lam := by
              rw [expect_coord a j0 (fun _ => (1 : ℝ)) (fun _ _ => rfl), expect_const, mul_one]
      · push Not at hx
        have : (fun J => if x ∈ R' J \ O then (1 : ℝ) else 0) = fun _ => 0 := by
          funext J
          rw [if_neg]
          intro hm
          obtain ⟨a, ha⟩ := mem_Rset.mp (mem_sdiff.mp hm).1
          exact (mem_sdiff.mp hm).2 (hx a _ ha)
        rw [this, expect_const]; positivity
    have := marginal_lemma (fun _ => 1 / (lam : ℝ) ^ s) (fun _ => by positivity) sum_uniform
      (submodular_union_left hf O) (fun S => hf0 _) univ (fun J => R' J \ O)
      (fun _ => subset_univ _) (by positivity : (0 : ℝ) ≤ 1 / lam) hπ
    rw [expect_eq_sum_mul]
    have e : ∀ J, O ∪ (R' J \ O) = O ∪ R' J := fun J => by
      ext x; simp only [mem_union, mem_sdiff]; tauto
    simp only [e, union_empty, zero_mul, zero_add] at this
    linarith
  linarith

/-- **Lemma 6.5.** `E[g(R)] ≥ (1 - (λ/(λ+1))^λ)(1 - η) g(O)`. -/
lemma IsFinalB.progressB (hF : MM.IsFinalB f d δ o τ) (hf : Submodular f) (hf0 : ∀ S, 0 ≤ f S)
    (ho_inj : Function.Injective o) :
    (1 - ((lam : ℝ) / (lam + 1)) ^ lam) * ((1 - 1 / lam) * f (univ.image o)) ≤
      expect fun J => f (Rset τ J) := by
  have hl : (1 : ℝ) ≤ lam := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne lam)
  have hL : 0 ≤ (1 - 1 / (lam : ℝ)) * f (univ.image o) := by
    have : 1 / (lam : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hl
    exact mul_nonneg (by linarith) (hf0 _)
  have hV0 : 0 ≤ Vn f ∅ τ (0 * s) := by
    unfold Vn; simp only [zero_mul, Rset_pre_zero, union_empty]; rw [expect_const]; exact hf0 _
  have h := recurrence lam (fun r => Vn f ∅ τ (r * s)) _ hL hV0
    (fun r hr => hF.round hf hf0 ho_inj hr)
  have e : Vn f ∅ τ (lam * s) = expect fun J => f (Rset τ J) := by
    unfold Vn; rw [mul_comm, hF.1]; simp only [empty_union]
  simpa [e] using h

/-! ### The pruned elements -/

/-- **Lemma 6.4(iii).** The element written by update `n` is pruned with probability at most
`η δ`. -/
lemma IsFinalB.prune_prob (hF : MM.IsFinalB f d δ o τ) (hδ0 : 0 ≤ δ)
    (hO0 : (MM.residual ∅ MM.feasible_empty s).Feasible (univ.image o)) {n : ℕ}
    (hn : n < s * lam) :
    expect (fun J => if MM.prunedAt o τ n J = none then (0 : ℝ) else 1) ≤ 1 / lam * δ := by
  set i := slotOf (s := s) n with hi
  set j := roundOf (lam := lam) s n
  have hent := hF.ent
  have hzero : (∀ J, MM.prunedAt o τ n J = none) →
      expect (fun J => if MM.prunedAt o τ n J = none then (0 : ℝ) else 1) ≤ 1 / lam * δ := by
    intro h
    rw [show (fun J => if MM.prunedAt o τ n J = none then (0 : ℝ) else 1) = fun _ => 0 from
      funext fun J => if_pos (h J), expect_const]
    positivity
  rcases hF.2 n hn with ⟨hnone, -⟩ | ⟨y, hy, hyo, -, -, -, hμ, -⟩
  · refine hzero fun J => ?_
    cases h : MM.prunedAt o τ n J with
    | none => rfl
    | some z =>
      obtain ⟨-, h2, -⟩ := prunedAt_some MM o τ n J h
      rw [hnone] at h2; cases h2
  rcases hyo with hyo | ⟨hyO, -⟩
  · refine hzero fun J => ?_
    cases h : MM.prunedAt o τ n J with
    | none => rfl
    | some z =>
      obtain ⟨-, h2, h3, -⟩ := prunedAt_some MM o τ n J h
      rw [hy] at h2; cases h2
      exact absurd hyo h3
  rw [pdist_pre τ le_rfl hn.le] at hμ
  set ν := MM.pdist o τ n
  have hind : ∀ J, (if MM.prunedAt o τ n J = none then (0 : ℝ) else 1) ≤
      if J i = j then (if (ν.Z J).Blocks y then 1 else 0) else 0 := by
    intro J
    cases h : MM.prunedAt o τ n J with
    | none => simp only [if_true]; split_ifs <;> norm_num
    | some z =>
      obtain ⟨hJ, h2, -, hpr⟩ := prunedAt_some MM o τ n J h
      change J i = j at hJ
      rw [hy] at h2; cases h2
      change MM.prunes (MM.pshadow o τ n J) i y at hpr
      have hJ' : Function.update J i j = J := by
        rw [Function.update_eq_self_iff]; exact hJ.symm
      obtain ⟨hA, -⟩ := pinv τ hent hO0 n hn.le J
      have hBf : (MM.residual ∅ MM.feasible_empty s).Feasible
          (Bset (MM.pshadow o τ n J) i) :=
        hA.subset (by rw [Hset_eq _ i]; exact subset_union_right)
      have hZ : (ν.Z J).Blocks y := by
        have e : ν.Z J = trace _ hBf := by
          simp only [ν, pdist]
          rw [dif_pos (by rw [hJ']; exact hBf)]
          congr 1 <;> rw [hJ']
        rw [e]
        unfold prunes at hpr
        rw [dif_pos hBf] at hpr
        exact hpr
      simp [hJ, hZ]
  calc expect (fun J => if MM.prunedAt o τ n J = none then (0 : ℝ) else 1)
      ≤ expect (fun J => if J i = j then (if (ν.Z J).Blocks y then (1 : ℝ) else 0) else 0) :=
        expect_mono hind
    _ = 1 / lam * expect (fun J => if (ν.Z J).Blocks y then (1 : ℝ) else 0) := by
        refine expect_coord i j _ (fun J v => ?_)
        simp only [ν, pdist, hi, Function.update_idem]
        rfl
    _ = 1 / lam * ν.prob y := by
        congr 1
        rw [expect_eq_sum_mul]
        unfold Dist.prob
        refine sum_congr rfl fun J _ => ?_
        simp only [ν, pdist]
        split_ifs <;> simp
    _ ≤ 1 / lam * δ := mul_le_mul_of_nonneg_left hμ (by positivity)

/-- `E[|P|] ≤ sδ`. -/
lemma IsFinalB.card_Pset (hF : MM.IsFinalB f d δ o τ) (hδ0 : 0 ≤ δ)
    (hO0 : (MM.residual ∅ MM.feasible_empty s).Feasible (univ.image o)) :
    expect (fun J => ((MM.Pset o τ (s * lam) J).card : ℝ)) ≤ s * δ := by
  calc expect (fun J => ((MM.Pset o τ (s * lam) J).card : ℝ))
      ≤ expect (fun J => ∑ n ∈ range (s * lam),
          (if MM.prunedAt o τ n J = none then (0 : ℝ) else 1)) := by
        refine expect_mono fun J => ?_
        have h := card_biUnion_le (s := range (s * lam))
          (t := fun n => (MM.prunedAt o τ n J).toFinset)
        have h' : ((MM.Pset o τ (s * lam) J).card : ℝ) ≤
            ∑ n ∈ range (s * lam), (((MM.prunedAt o τ n J).toFinset).card : ℝ) := by
          exact_mod_cast h
        refine h'.trans (sum_le_sum fun n _ => ?_)
        cases MM.prunedAt o τ n J <;> simp
    _ = ∑ n ∈ range (s * lam),
          expect (fun J => if MM.prunedAt o τ n J = none then (0 : ℝ) else 1) := expect_sum _ _
    _ ≤ ∑ n ∈ range (s * lam), 1 / (lam : ℝ) * δ :=
        sum_le_sum fun n hn => hF.prune_prob hδ0 hO0 (mem_range.mp hn)
    _ = s * δ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        have : (lam : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne lam
        push_cast; field_simp

/-- **Lemma 6.6** (feasibility): `R \ P ⊆ Ĥ`, so `R \ P` is feasible. -/
lemma IsFinalB.feasible_sdiff (hF : MM.IsFinalB f d δ o τ)
    (hO0 : (MM.residual ∅ MM.feasible_empty s).Feasible (univ.image o)) (J : Fin s → Fin lam) :
    MM.Feasible (Rset τ J \ MM.Pset o τ (s * lam) J) := by
  have hent := hF.ent
  obtain ⟨hA, -, -, hD⟩ := pinv τ hent hO0 (s * lam) le_rfl J
  set Q := Rset τ J \ MM.Pset o τ (s * lam) J
  have hQH : Q ⊆ Hset (MM.pshadow o τ (s * lam) J) := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_Rset.mp (mem_sdiff.mp hx).1
    rcases hD a x (idx_lt a (J a)) ha with h | h
    · exact mem_biUnion.mpr ⟨a, mem_univ _, by simp [h]⟩
    · exact absurd h (mem_sdiff.mp hx).2
  have hQadd : ∀ x ∈ Q, MM.Addable ∅ x := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_Rset.mp (mem_sdiff.mp hx).1
    exact (hent a (J a) x ha).1
  have hQcard : Q.card ≤ s := (card_le_card sdiff_subset).trans (Rset_card_le τ J)
  have := residual_feasible_iff ∅ MM.feasible_empty s hQadd hQcard
  rw [empty_union] at this
  exact this.mp (hA.subset hQH)

/-- **Lemma 6.6** (value): `E[g(R \ P)] ≥ E[g(R)] - sδ·OPT`. -/
lemma IsFinalB.prune_bound (hF : MM.IsFinalB f d δ o τ) (hf : Submodular f)
    (hf0 : ∀ S, 0 ≤ f S) (hδ0 : 0 ≤ δ)
    (hO0 : (MM.residual ∅ MM.feasible_empty s).Feasible (univ.image o)) (OPT : ℝ)
    (hopt : ∀ y, MM.Feasible {y} → f {y} ≤ OPT) (hOPT : 0 ≤ OPT) :
    (expect fun J => f (Rset τ J)) - s * δ * OPT ≤
      expect fun J => f (Rset τ J \ MM.Pset o τ (s * lam) J) := by
  have hent := hF.ent
  have hpt : ∀ J, f (Rset τ J) - (MM.Pset o τ (s * lam) J).card * OPT ≤
      f (Rset τ J \ MM.Pset o τ (s * lam) J) := by
    intro J
    set R := Rset τ J
    set P := MM.Pset o τ (s * lam) J
    have h := le_add_sum_marginal hf (R \ P) (R ∩ P)
    have e : (R \ P) ∪ (R ∩ P) = R := sdiff_union_inter R P
    rw [e] at h
    have hterm : ∀ y ∈ R ∩ P, marginal f y (R \ P) ≤ OPT := by
      intro y hy
      have hyR := (mem_inter.mp hy).1
      have hyP := (mem_inter.mp hy).2
      have h1 : marginal f y (R \ P) ≤ marginal f y ∅ :=
        marginal_antitone hf (empty_subset _) (fun h => (mem_sdiff.mp h).2 hyP)
      obtain ⟨a, ha⟩ := mem_Rset.mp hyR
      have hfeas : MM.Feasible {y} := by
        have := (hent a (J a) y ha).1.2
        simpa using this
      have h2 : marginal f y ∅ ≤ f {y} := by
        unfold marginal; simp only [insert_empty]; linarith [hf0 ∅]
      linarith [hopt y hfeas]
    have hsum : ∑ y ∈ R ∩ P, marginal f y (R \ P) ≤ P.card * OPT := by
      calc ∑ y ∈ R ∩ P, marginal f y (R \ P) ≤ ∑ _y ∈ R ∩ P, OPT := sum_le_sum hterm
        _ = (R ∩ P).card * OPT := by rw [sum_const, nsmul_eq_mul]
        _ ≤ P.card * OPT := by
            refine mul_le_mul_of_nonneg_right ?_ hOPT
            exact_mod_cast card_le_card inter_subset_right
    linarith
  have h1 := expect_mono hpt
  rw [expect_sub] at h1
  have h2 : expect (fun J => ((MM.Pset o τ (s * lam) J).card : ℝ) * OPT) ≤ s * δ * OPT := by
    rw [show (fun J => ((MM.Pset o τ (s * lam) J).card : ℝ) * OPT) =
      fun J => OPT * ((MM.Pset o τ (s * lam) J).card : ℝ) from funext fun J => mul_comm _ _]
    rw [show expect (fun J => OPT * ((MM.Pset o τ (s * lam) J).card : ℝ)) =
        OPT * expect (fun J => ((MM.Pset o τ (s * lam) J).card : ℝ)) by
      rw [expect_eq_sum_mul, expect_eq_sum_mul, mul_sum]
      exact sum_congr rfl fun J _ => by ring]
    have := mul_le_mul_of_nonneg_left (hF.card_Pset hδ0 hO0) hOPT
    linarith
  linarith

end Final

/-- **Lemmas 6.4–6.6 combined (proof of Theorem 1.3(ii)).** For the final state of the good
branch, some outcome `J` has a feasible subset `R(J) \ P(J)` of value at least
`(1 - 1/e - 2/λ) f(O)`. -/
theorem final_atMost {s lam : ℕ} [NeZero s] [NeZero lam] (MM : Matchoid α l)
    (f : Finset α → ℝ) (d : ℕ) (δ : ℝ) (hf : Submodular f) (hf0 : ∀ S, 0 ≤ f S)
    (hδ0 : 0 ≤ δ) (hδ : (s : ℝ) * δ ≤ 1 / (4 * (lam : ℝ) ^ 2)) (hlam : 2 ≤ lam)
    (o : Fin s → α) (ho_inj : Function.Injective o)
    (hO0 : (MM.residual ∅ MM.feasible_empty s).Feasible (univ.image o))
    (hopt : ∀ y, MM.Feasible {y} → f {y} ≤ f (univ.image o))
    (τ : Fin s → Fin lam → Option α) (hF : MM.IsFinalB f d δ o τ) :
    ∃ Q, (∃ J, Q ⊆ Rset τ J) ∧ MM.Feasible Q ∧
      (1 - Real.exp (-1) - 2 / lam) * f (univ.image o) ≤ f Q := by
  have hl : (2 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hl0 : (0 : ℝ) < lam := by linarith
  set OPT := f (univ.image o)
  have hOPT : 0 ≤ OPT := hf0 _
  have hprog := hF.progressB hf hf0 ho_inj
  have hratio := ratio_bound lam (by omega)
  have hprune := hF.prune_bound hf hf0 hδ0 hO0 OPT hopt hOPT
  set E := expect fun J => f (Rset τ J \ MM.Pset o τ (s * lam) J)
  have hE : (1 - Real.exp (-1) - 2 / lam) * OPT ≤ E := by
    have he := Real.exp_pos (-1)
    have he1 : Real.exp (-1) < 1 := by have := Real.exp_neg_one_lt_d9; linarith
    set u := 1 / (lam : ℝ) with hu
    have hu0 : 0 < u := by positivity
    have hu1 : u ≤ 1 / 2 := by rw [hu, div_le_div_iff₀ hl0 (by norm_num)]; linarith
    have e2 : 1 / (2 * (lam : ℝ)) = u / 2 := by rw [hu]; field_simp
    have e3 : 2 / (lam : ℝ) = 2 * u := by rw [hu]; field_simp
    have e4 : 1 / (4 * (lam : ℝ) ^ 2) = u ^ 2 / 4 := by rw [hu]; field_simp
    rw [e2] at hratio
    rw [e3]
    rw [e4] at hδ
    have h1 : (1 - Real.exp (-1) - u / 2) * ((1 - u) * OPT) ≤
        (1 - ((lam : ℝ) / (lam + 1)) ^ lam) * ((1 - u) * OPT) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hOPT)
    have h2 : (s : ℝ) * δ * OPT ≤ u ^ 2 / 4 * OPT := mul_le_mul_of_nonneg_right hδ hOPT
    have h3 : (1 - Real.exp (-1) - 2 * u) * OPT ≤
        (1 - Real.exp (-1) - u / 2) * ((1 - u) * OPT) - u ^ 2 / 4 * OPT := by
      have : (1 - Real.exp (-1) - 2 * u) ≤
          (1 - Real.exp (-1) - u / 2) * (1 - u) - u ^ 2 / 4 := by
        nlinarith [mul_pos hu0 he]
      nlinarith
    linarith
  obtain ⟨J, hJ⟩ := exists_ge_expect (fun J => f (Rset τ J \ MM.Pset o τ (s * lam) J))
  exact ⟨_, ⟨J, sdiff_subset⟩, hF.feasible_sdiff hO0 J, hE.trans hJ⟩

section Output

variable (MM : Matchoid α l) (f : Finset α → ℝ) (d : ℕ) (δ : ℝ)

/-- Every examined set has at most `s` elements. -/
lemma mfill_card_le {s lam : ℕ} [NeZero s] [NeZero lam] (exact : Prop) :
    ∀ (m : ℕ) (τ : Fin s → Fin lam → Option α), ∀ S ∈ MM.mfill f d δ exact m τ, S.card ≤ s
  | 0, τ, S, hS => by
    obtain ⟨⟨J, hJ⟩, -⟩ := (mem_mleaves MM exact τ S).mp hS
    exact (card_le_card hJ).trans (Rset_card_le τ J)
  | m + 1, τ, S, hS => by
    rcases mem_union.mp hS with h | h
    · obtain ⟨y, -, hy⟩ := mem_biUnion.mp h
      exact mfill_card_le exact m _ S hy
    · exact mfill_card_le exact m τ S h

/-- The algorithm of Theorem 1.3(ii): a set of maximum value among `∅` and the sets examined
by `BlankSearch(s)` for `s = 1, …, k` in setting (ii). -/
def algorithmAtMost (k lam : ℕ) [NeZero lam] : Finset α :=
  let T := insert ∅ ((range k).biUnion fun s' => MM.msearch f d δ False (s' + 1) lam)
  (T.exists_max_image f ⟨∅, mem_insert_self _ _⟩).choose

/-- **Theorem 1.3(ii).** Let `𝕄` be a `t`-matchoid (`t ≥ 1`), `f` nonnegative submodular,
`k ≥ 1`, `0 < ε < 1`, `λ = ⌈2/ε⌉`, `d = tk`, `δ = 1/(4kλ²)`. If `O` is a feasible set of
maximum value among the feasible sets of size at most `k`, the restart-free algorithm returns
a feasible set `S` of size at most `k` with `f(S) ≥ (1 - 1/e - ε) f(O)`. -/
theorem theorem_1_3_atMost (hf : Submodular f) (hf0 : ∀ S, 0 ≤ f S) {t k : ℕ}
    (ht : MM.FreqLe' t) (ht1 : 1 ≤ t) (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (lam : ℕ) (hlam : lam = ⌈2 / ε⌉₊) [NeZero lam] (O : Finset α) (hO : MM.Feasible O)
    (hOk : O.card ≤ k) (hopt : ∀ S, MM.Feasible S → S.card ≤ k → f S ≤ f O) :
    ∃ S, MM.algorithmAtMost f (t * k) (1 / (4 * k * (lam : ℝ) ^ 2)) k lam = S ∧
      MM.Feasible S ∧ S.card ≤ k ∧ (1 - Real.exp (-1) - ε) * f O ≤ f S := by
  have hlamε : 2 / ε ≤ lam := by rw [hlam]; exact Nat.le_ceil _
  have h2ε : (2 : ℝ) < 2 / ε := by rw [lt_div_iff₀ hε0]; linarith
  have hlam2 : 2 ≤ lam := by
    have : (2 : ℝ) < lam := lt_of_lt_of_le h2ε hlamε
    exact_mod_cast this.le
  have hlampos : (0 : ℝ) < lam := by positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set δ' : ℝ := 1 / (4 * k * (lam : ℝ) ^ 2)
  have hδ0 : 0 ≤ δ' := by positivity
  have hδk : (k : ℝ) * δ' ≤ 1 / (4 * (lam : ℝ) ^ 2) := by
    simp only [δ']; field_simp; rfl
  have hd0 : 0 < t * k := Nat.mul_pos ht1 hk
  have hfO := hf0 O
  have hε2 : 2 / (lam : ℝ) ≤ ε := by
    rw [div_le_iff₀ hlampos]; rw [div_le_iff₀ hε0] at hlamε; linarith
  set T := insert ∅ ((range k).biUnion fun s' => MM.msearch f (t * k) δ' False (s' + 1) lam)
  have hTspec : ∀ S ∈ T, MM.Feasible S ∧ S.card ≤ k := by
    intro S hS
    rcases mem_insert.mp hS with rfl | h
    · exact ⟨MM.feasible_empty, by simp⟩
    · obtain ⟨s', hs', hS'⟩ := mem_biUnion.mp h
      exact ⟨(mfill_spec MM f (t * k) δ' False _ _ S hS').1,
        (mfill_card_le MM f (t * k) δ' False _ _ S hS').trans (by
          have := mem_range.mp hs'; omega)⟩
  -- a good set among the examined ones
  have hgood : ∃ S0 ∈ T, (1 - Real.exp (-1) - ε) * f O ≤ f S0 := by
    rcases Nat.eq_zero_or_pos O.card with h0 | hpos
    · have hO0 : O = ∅ := card_eq_zero.mp h0
      refine ⟨∅, mem_insert_self _ _, ?_⟩
      rw [hO0] at hfO ⊢
      have := Real.exp_pos (-1)
      nlinarith
    obtain ⟨s', hs'⟩ : ∃ s', O.card = s' + 1 := ⟨O.card - 1, by omega⟩
    let e := O.equivFin
    let o : Fin (s' + 1) → α := fun a => (e.symm (Fin.cast hs'.symm a)).1
    have ho_inj : Function.Injective o := by
      intro a b h
      have := Subtype.ext h
      simpa using this
    have ho_mem : ∀ a, o a ∈ O := fun a => (e.symm (Fin.cast hs'.symm a)).2
    have hOo : univ.image o = O := by
      ext x
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩; exact ho_mem a
      · intro hx
        exact ⟨Fin.cast hs' (e ⟨x, hx⟩), by simp [o]⟩
    have ho_add : ∀ a, MM.Addable ∅ (o a) := fun a =>
      ⟨notMem_empty _, hO.subset (by simp [ho_mem a])⟩
    have hO0 : (MM.residual ∅ MM.feasible_empty (s' + 1)).Feasible (univ.image o) := by
      have := residual_feasible_iff ∅ MM.feasible_empty (s' + 1) (S := univ.image o)
        (fun x hx => by obtain ⟨a, -, rfl⟩ := mem_image.mp hx; exact ho_add a)
        (card_image_le.trans (by simp))
      rw [this, empty_union, hOo]; exact hO
    have hτ0 : pre (fun (_ : Fin (s' + 1)) (_ : Fin lam) => (none : Option α))
        ((s' + 1) * lam - (s' + 1) * lam) = fun _ _ => none := by
      funext i j; simp [pre]
    have hdt : t * (s' + 1 - 1) ≤ t * k := Nat.mul_le_mul_left t (by omega)
    obtain ⟨τf, hpre, hP, hsub⟩ := branchB MM f (t * k) δ' ht hdt hd0 hδ0 o ho_inj ho_add hO0
      False ((s' + 1) * lam) le_rfl _ hτ0 (fun n hn => by omega)
    have hδs : ((s' + 1 : ℕ) : ℝ) * δ' ≤ 1 / (4 * (lam : ℝ) ^ 2) :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show s' + 1 ≤ k by omega)) hδ0)
        hδk
    have hopt' : ∀ y, MM.Feasible {y} → f {y} ≤ f (univ.image o) := by
      intro y hy; rw [hOo]; exact hopt {y} hy (by simp; omega)
    obtain ⟨Q, ⟨J, hQJ⟩, hQF, hQval⟩ := final_atMost MM f (t * k) δ' hf hf0 hδ0 hδs hlam2 o
      ho_inj hO0 hopt' τf ⟨hpre, hP⟩
    rw [hOo] at hQval
    refine ⟨Q, ?_, ?_⟩
    · refine mem_insert_of_mem (mem_biUnion.mpr ⟨s', mem_range.mpr (by omega), ?_⟩)
      exact hsub ((mem_mleaves MM False τf Q).mpr ⟨⟨J, hQJ⟩, hQF, fun h => h.elim⟩)
    · have : (1 - Real.exp (-1) - ε) * f O ≤ (1 - Real.exp (-1) - 2 / lam) * f O :=
        mul_le_mul_of_nonneg_right (by linarith) hfO
      linarith
  obtain ⟨S0, hS0, hS0val⟩ := hgood
  unfold algorithmAtMost
  obtain ⟨hmem, hmax⟩ := (T.exists_max_image f ⟨∅, mem_insert_self _ _⟩).choose_spec
  obtain ⟨h1, h2⟩ := hTspec _ hmem
  exact ⟨_, rfl, h1, h2, hS0val.trans (hmax S0 hS0)⟩

end Output

end Matchoid

end

end MatchoidFPT
