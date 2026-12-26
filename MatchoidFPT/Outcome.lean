module

public import MatchoidFPT.Analysis

@[expose] public section

namespace MatchoidFPT

/-!
# The value of a single outcome (Lemma 6.6)

`outcome_bound`: if no element is an entry of two different rows, then every outcome `P` of
the random solution satisfies `g(P) ≤ 4λ² E[g(R)]`. The proof uses the probability space of
pairs `(J_i, ξ_i)` with independent fair bits `ξ_i`; row `i` is marked if `J_i = j_i` and
`ξ_i = 1`. Letters: `Kset` is the paper's `P₀` (entries of the constant rows), `Qof I` is `P'`,
and `markedSet` is `Z`.
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} [Fintype α]

section Outcome

variable {s lam : ℕ} [NeZero lam]

lemma card_piFinset_update {β : Type*} (S : Fin s → Finset β) (a : Fin s) (T : Finset β) :
    (Fintype.piFinset (Function.update S a T)).card * (S a).card =
      (Fintype.piFinset S).card * T.card := by
  rw [Fintype.card_piFinset, Fintype.card_piFinset]
  have e : ∀ b, (Function.update S a T b).card =
      Function.update (fun b => (S b).card) a T.card b := by
    intro b; by_cases h : b = a
    · subst h; simp
    · simp [Function.update_of_ne h]
  simp_rw [e]
  rw [prod_update_of_mem (mem_univ a), ← mul_prod_erase univ (fun b => (S b).card) (mem_univ a),
    sdiff_singleton_eq_erase]
  ring

variable (τ : Fin s → Fin lam → Option α) (J0 : Fin s → Fin lam)

/-- Row `i` is constant if all its cells hold the same element. -/
def constSlot (i : Fin s) : Prop := ∃ y, ∀ j, τ i j = some y

/-- The entries `P₀` of the constant rows. -/
def Kset : Finset α := (univ.filter (constSlot τ)).biUnion fun i => (τ i (J0 i)).toFinset

/-- `P' = P₀ ∪ {τ_i(j_i) : i ∈ I}` for a set `I` of marked rows. -/
def Qof (I0 : Finset (Fin s)) : Finset α :=
  Kset τ J0 ∪ I0.biUnion fun i => (τ i (J0 i)).toFinset

/-- The marked rows `Z`: `J_i = j_i` and `ξ_i = 1`. -/
def markedSet (ω : Fin s → Fin lam × Bool) : Finset (Fin s) :=
  univ.filter fun i => ω i = (J0 i, true)

lemma Kset_subset_Rset {J : Fin s → Fin lam} : Kset τ J0 ⊆ Rset τ J := by
  intro x hx
  obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
  obtain ⟨y, hy⟩ := (mem_filter.mp hi).2
  rw [hy, Option.mem_toFinset, Option.mem_def] at hx
  cases hx
  exact mem_Rset.mpr ⟨i, hy (J i)⟩

lemma Qof_subset_Rset {I0 : Finset (Fin s)} {J : Fin s → Fin lam}
    (h : ∀ i ∈ I0, J i = J0 i) : Qof τ J0 I0 ⊆ Rset τ J := by
  refine union_subset (Kset_subset_Rset τ J0) ?_
  intro x hx
  obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
  rw [Option.mem_toFinset, Option.mem_def] at hx
  exact mem_Rset.mpr ⟨i, by rw [h i hi]; exact hx⟩

lemma sum_fst (G : (Fin s → Fin lam) → ℝ) :
    ∑ ω : Fin s → Fin lam × Bool, G (fun i => (ω i).1) = 2 ^ s * ∑ J, G J := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin s) (fun _ => Fin lam) (fun _ => Bool)).symm.sum_comp]
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  rw [mul_sum]
  push_cast
  rfl

lemma card_Omega : (Fintype.card (Fin s → Fin lam × Bool) : ℝ) = (2 * lam : ℝ) ^ s := by
  simp [Fintype.card_fun, Fintype.card_prod, mul_comm]

/-- **Lemma 6.6.** If no element is an entry of two different rows, then every outcome
`P = R(J₀)` satisfies `g(P) ≤ 4λ² E[g(R)]`, where `g(S) = f(A ∪ S)`. -/
theorem outcome_bound {f : Finset α → ℝ} (hf : Submodular f) (hf0 : ∀ S, 0 ≤ f S)
    (A : Finset α)
    (hslot : ∀ i j i' j' y, τ i j = some y → τ i' j' = some y → i' = i) :
    f (A ∪ Rset τ J0) ≤ (2 * lam : ℝ) ^ 2 * expect fun J => f (A ∪ Rset τ J) := by
  have hl1 : (1 : ℝ) ≤ lam := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne lam)
  have hl : (0 : ℝ) < lam := by linarith
  set N : ℝ := (2 * lam : ℝ) ^ s with hN
  have hNpos : 0 < N := by positivity
  set P0 := Rset τ J0
  set K := Kset τ J0
  set Pw : (Fin s → Fin lam × Bool) → ℝ := fun _ => 1 / N
  have hPw0 : ∀ ω, 0 ≤ Pw ω := fun _ => by positivity
  have hPw1 : ∑ ω, Pw ω = 1 := by
    simp only [Pw, sum_const, card_univ, nsmul_eq_mul, card_Omega, ← hN]
    field_simp
  have hKP : K ⊆ P0 := Kset_subset_Rset τ J0
  have hQP : ∀ I0, Qof τ J0 I0 ⊆ P0 := by
    intro I0
    refine union_subset hKP ?_
    intro x hx
    obtain ⟨i, -, hx⟩ := mem_biUnion.mp hx
    rw [Option.mem_toFinset, Option.mem_def] at hx
    exact mem_Rset.mpr ⟨i, hx⟩
  -- the probability that a row is marked
  have hmark : ∀ i : Fin s,
      ((univ.filter fun ω : Fin s → Fin lam × Bool => ω i = (J0 i, true)).card : ℝ) * (2 * lam) =
        N := by
    intro i
    have e : (univ.filter fun ω : Fin s → Fin lam × Bool => ω i = (J0 i, true)) =
        Fintype.piFinset (Function.update (fun _ => (univ : Finset (Fin lam × Bool))) i
          {(J0 i, true)}) := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h b
        by_cases hb : b = i
        · subst hb; simp [h]
        · simp [Function.update_of_ne hb]
      · intro h
        have := h i
        simpa using this
    have := card_piFinset_update (fun _ => (univ : Finset (Fin lam × Bool))) i {(J0 i, true)}
    rw [← e] at this
    have hu : (Fintype.piFinset fun _ : Fin s => (univ : Finset (Fin lam × Bool))).card =
        Fintype.card (Fin s → Fin lam × Bool) := by
      rw [Fintype.piFinset_univ, card_univ]
    rw [hu] at this
    have h2 : ((univ : Finset (Fin lam × Bool)).card : ℝ) = 2 * lam := by
      simp [card_univ, Fintype.card_prod, mul_comm]
    have := congrArg (fun n : ℕ => (n : ℝ)) this
    simp only [Nat.cast_mul, card_singleton, Nat.cast_one, mul_one] at this
    rw [h2, card_Omega] at this
    exact this
  -- Step A: `E[g(Q)] ≥ g(P) / (2λ)`
  have stepA : 1 / (2 * lam) * f (A ∪ P0) ≤
      ∑ ω, Pw ω * f (A ∪ Qof τ J0 (markedSet J0 ω)) := by
    have hπ : ∀ x ∈ P0 \ K, 1 / (2 * lam) ≤ inclProb Pw
        (fun ω => Qof τ J0 (markedSet J0 ω) \ K) x ∧
        inclProb Pw (fun ω => Qof τ J0 (markedSet J0 ω) \ K) x ≤ 1 / (2 * lam) := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_Rset.mp (mem_sdiff.mp hx).1
      have hiff : ∀ ω, x ∈ Qof τ J0 (markedSet J0 ω) \ K ↔ ω i = (J0 i, true) := by
        intro ω
        constructor
        · intro hm
          rcases mem_union.mp (mem_sdiff.mp hm).1 with h | h
          · exact absurd h (mem_sdiff.mp hm).2
          obtain ⟨i', hi', hx'⟩ := mem_biUnion.mp h
          rw [Option.mem_toFinset, Option.mem_def] at hx'
          have := hslot i (J0 i) i' (J0 i') x hi hx'
          subst this
          exact (mem_filter.mp hi').2
        · intro hω
          refine mem_sdiff.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨i, ?_, ?_⟩),
            (mem_sdiff.mp hx).2⟩
          · exact mem_filter.mpr ⟨mem_univ _, hω⟩
          · rw [Option.mem_toFinset, Option.mem_def]; exact hi
      have e : inclProb Pw (fun ω => Qof τ J0 (markedSet J0 ω) \ K) x = 1 / (2 * lam) := by
        unfold inclProb
        simp only [hiff, Pw]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have := hmark i
        field_simp
        linarith
      rw [e]; exact ⟨le_rfl, le_rfl⟩
    have hml := marginal_lemma Pw hPw0 hPw1 (submodular_union_left hf (A ∪ K)) (fun S => hf0 _)
      (P0 \ K) (fun ω => Qof τ J0 (markedSet J0 ω) \ K)
      (fun ω => sdiff_subset_sdiff (hQP _) (subset_refl _)) le_rfl hπ
    have e1 : (A ∪ K) ∪ (P0 \ K) = A ∪ P0 := by
      ext x; simp only [mem_union, mem_sdiff]
      constructor
      · rintro ((h | h) | ⟨h, -⟩)
        · exact Or.inl h
        · exact Or.inr (hKP h)
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · by_cases h' : x ∈ K
          · exact Or.inl (Or.inr h')
          · exact Or.inr ⟨h, h'⟩
    have e2 : ∀ ω, (A ∪ K) ∪ (Qof τ J0 (markedSet J0 ω) \ K) = A ∪ Qof τ J0 (markedSet J0 ω) := by
      intro ω
      ext x; simp only [mem_union, mem_sdiff, Qof]
      tauto
    simp only [e1, e2, union_empty] at hml
    have h0 : 0 ≤ (1 - 1 / (2 * (lam : ℝ))) * f (A ∪ K) := by
      have : 1 / (2 * (lam : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      exact mul_nonneg (by linarith) (hf0 _)
    linarith
  -- Step B: on the outcomes with a fixed set `I₀` of marked rows, `E[g(R)] ≥ g(Q) / (2λ)`
  have stepB : ∀ I0 : Finset (Fin s),
      1 / (2 * lam) * ∑ ω ∈ univ.filter (fun ω => markedSet J0 ω = I0),
          f (A ∪ Qof τ J0 (markedSet J0 ω)) ≤
        ∑ ω ∈ univ.filter (fun ω => markedSet J0 ω = I0), f (A ∪ Rset τ fun i => (ω i).1) := by
    intro I0
    set Φ := univ.filter fun ω : Fin s → Fin lam × Bool => markedSet J0 ω = I0 with hΦ
    rcases Φ.eq_empty_or_nonempty with h | hne
    · simp [h]
    set QI := Qof τ J0 I0
    have hΦQ : ∀ ω ∈ Φ, markedSet J0 ω = I0 := fun ω hω => (mem_filter.mp hω).2
    have hQR : ∀ ω ∈ Φ, QI ⊆ Rset τ fun i => (ω i).1 := by
      intro ω hω
      refine Qof_subset_Rset τ J0 fun i hi => ?_
      rw [← hΦQ ω hω] at hi
      simp only [markedSet, mem_filter, mem_univ, true_and] at hi
      rw [hi]
    have hΦpos : (0 : ℝ) < Φ.card := by exact_mod_cast hne.card_pos
    -- the fiber is a product set
    set S : Fin s → Finset (Fin lam × Bool) := fun b =>
      if b ∈ I0 then {(J0 b, true)} else univ.erase (J0 b, true)
    have hΦS : Φ = Fintype.piFinset S := by
      ext ω
      simp only [hΦ, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, S]
      constructor
      · intro h b
        rw [← h]
        by_cases hb : ω b = (J0 b, true)
        · simp [markedSet, hb]
        · simp [markedSet, hb]
      · intro h
        ext b
        simp only [markedSet, mem_filter, mem_univ, true_and]
        have := h b
        split_ifs at this with hb
        · simpa [hb] using this
        · simp only [mem_erase] at this
          simp [hb, this.1]
    have hcount : ∀ x, ((Φ.filter fun ω => x ∈ (Rset τ fun i => (ω i).1) \ QI).card : ℝ) ≤
        (1 - 1 / (2 * lam)) * Φ.card := by
      intro x
      by_cases hex : ∃ ω1 ∈ Φ, x ∈ (Rset τ fun i => (ω1 i).1) \ QI
      · obtain ⟨ω1, hω1, hx1⟩ := hex
        obtain ⟨a, ha⟩ := mem_Rset.mp (mem_sdiff.mp hx1).1
        have haI : a ∉ I0 := by
          intro haI
          have : ω1 a = (J0 a, true) := by
            have h := hΦQ ω1 hω1 ▸ haI
            simpa [markedSet] using h
          apply (mem_sdiff.mp hx1).2
          refine mem_union_right _ (mem_biUnion.mpr ⟨a, haI, ?_⟩)
          rw [Option.mem_toFinset, Option.mem_def]
          rw [this] at ha
          exact ha
        have hnc : ¬ constSlot τ a := by
          intro hc
          apply (mem_sdiff.mp hx1).2
          refine mem_union_left _ (mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hc⟩, ?_⟩)
          obtain ⟨y, hy⟩ := hc
          rw [hy] at ha ⊢
          rw [Option.mem_toFinset, Option.mem_def]
          exact ha
        -- at most `λ - 1` cells of row `a` hold `x`
        have hfew : (univ.filter fun v : Fin lam => τ a v = some x).card ≤ lam - 1 := by
          have hlt : (univ.filter fun v : Fin lam => τ a v = some x).card < lam := by
            have : (univ.filter fun v : Fin lam => τ a v = some x) ≠ univ := by
              intro h
              apply hnc
              refine ⟨x, fun j => ?_⟩
              have : j ∈ (univ.filter fun v : Fin lam => τ a v = some x) := by
                rw [h]; exact mem_univ j
              exact (mem_filter.mp this).2
            have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, this⟩)
            simpa using this
          omega
        set T := (S a).filter fun p : Fin lam × Bool => τ a p.1 = some x
        have hT : T.card ≤ 2 * (lam - 1) := by
          have hsub : T ⊆ (univ.filter fun v : Fin lam => τ a v = some x) ×ˢ univ := by
            intro p hp
            simp only [T, mem_filter] at hp
            simp [hp.2]
          have := card_le_card hsub
          rw [card_product] at this
          simp only [card_univ, Fintype.card_bool] at this
          omega
        have hSa : (S a).card = 2 * lam - 1 := by
          simp only [S, if_neg haI]
          rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool]
          ring_nf
        have hsub : (Φ.filter fun ω => x ∈ (Rset τ fun i => (ω i).1) \ QI) ⊆
            Fintype.piFinset (Function.update S a T) := by
          intro ω hω
          obtain ⟨hωΦ, hxω⟩ := mem_filter.mp hω
          rw [hΦS] at hωΦ
          rw [Fintype.mem_piFinset] at hωΦ ⊢
          intro b
          by_cases hb : b = a
          · rw [hb, Function.update_self]
            obtain ⟨a', ha'⟩ := mem_Rset.mp (mem_sdiff.mp hxω).1
            have := hslot a (ω1 a).1 a' (ω a').1 x ha ha'
            subst this
            exact mem_filter.mpr ⟨hb ▸ hωΦ b, ha'⟩
          · rw [Function.update_of_ne hb]; exact hωΦ b
        have hratio := card_piFinset_update S a T
        rw [← hΦS] at hratio
        have h1 := card_le_card hsub
        have hl2 : (2 : ℝ) ≤ 2 * lam := by linarith
        have hSa' : ((S a).card : ℝ) = 2 * lam - 1 := by
          rw [hSa]
          have : 1 ≤ 2 * lam := by have := Nat.one_le_iff_ne_zero.mpr (NeZero.ne lam); omega
          push_cast [this]; ring
        have hT' : (T.card : ℝ) ≤ 2 * lam - 2 := by
          have : (T.card : ℝ) ≤ ((2 * (lam - 1) : ℕ) : ℝ) := by exact_mod_cast hT
          have hl' : 1 ≤ lam := Nat.one_le_iff_ne_zero.mpr (NeZero.ne lam)
          push_cast [hl'] at this
          linarith
        have hr : ((Fintype.piFinset (Function.update S a T)).card : ℝ) * (2 * lam - 1) =
            Φ.card * T.card := by
          rw [← hSa']; exact_mod_cast hratio
        have hc1 : ((Φ.filter fun ω => x ∈ (Rset τ fun i => (ω i).1) \ QI).card : ℝ) ≤
            (Fintype.piFinset (Function.update S a T)).card := by exact_mod_cast h1
        have hpos : (0 : ℝ) < 2 * lam - 1 := by linarith
        have key : ((Fintype.piFinset (Function.update S a T)).card : ℝ) ≤
            (2 * lam - 2) / (2 * lam - 1) * Φ.card := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hpos, hr]
          nlinarith [hΦpos]
        have hfrac : (2 * (lam : ℝ) - 2) / (2 * lam - 1) ≤ 1 - 1 / (2 * lam) := by
          rw [div_le_iff₀ hpos]
          have : (1 - 1 / (2 * (lam : ℝ))) * (2 * lam - 1) = 2 * lam - 2 + 1 / (2 * lam) := by
            field_simp; ring
          rw [this]
          have : 0 < 1 / (2 * (lam : ℝ)) := by positivity
          linarith
        calc _ ≤ ((Fintype.piFinset (Function.update S a T)).card : ℝ) := hc1
          _ ≤ (2 * lam - 2) / (2 * lam - 1) * Φ.card := key
          _ ≤ (1 - 1 / (2 * lam)) * Φ.card := mul_le_mul_of_nonneg_right hfrac hΦpos.le
      · push Not at hex
        have : (Φ.filter fun ω => x ∈ (Rset τ fun i => (ω i).1) \ QI) = ∅ :=
          filter_eq_empty_iff.mpr fun ω hω => hex ω hω
        rw [this, card_empty, Nat.cast_zero]
        have : 1 / (2 * (lam : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        exact mul_nonneg (by linarith) hΦpos.le
    let P : Φ → ℝ := fun _ => 1 / Φ.card
    have hP0 : ∀ ω, 0 ≤ P ω := fun _ => by positivity
    have hP1 : ∑ ω, P ω = 1 := by
      simp only [P, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      field_simp
    have hπ : ∀ x ∈ (univ : Finset α), (0 : ℝ) ≤
        inclProb P (fun ω => (Rset τ fun i => (ω.1 i).1) \ QI) x ∧
        inclProb P (fun ω => (Rset τ fun i => (ω.1 i).1) \ QI) x ≤ 1 - 1 / (2 * lam) := by
      intro x _
      have e : inclProb P (fun ω => (Rset τ fun i => (ω.1 i).1) \ QI) x =
          ((Φ.filter fun ω => x ∈ (Rset τ fun i => (ω i).1) \ QI).card : ℝ) / Φ.card := by
        unfold inclProb
        rw [Finset.sum_coe_sort Φ (fun ω => if x ∈ (Rset τ fun i => (ω i).1) \ QI then
            1 / (Φ.card : ℝ) else 0), ← sum_filter, sum_const, nsmul_eq_mul]
        ring
      rw [e]
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hΦpos]
      exact hcount x
    have hq : (0 : ℝ) ≤ 1 - 1 / (2 * lam) := by
      have : 1 / (2 * (lam : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have hml := marginal_lemma P hP0 hP1 (submodular_union_left hf (A ∪ QI)) (fun S => hf0 _)
      univ (fun ω => (Rset τ fun i => (ω.1 i).1) \ QI) (fun _ => subset_univ _) hq hπ
    simp only [zero_mul, zero_add, union_empty] at hml
    have hsumR : ∑ ω, P ω * f ((A ∪ QI) ∪ ((Rset τ fun i => (ω.1 i).1) \ QI)) =
        1 / Φ.card * ∑ ω ∈ Φ, f (A ∪ Rset τ fun i => (ω i).1) := by
      rw [mul_sum]
      rw [← Finset.sum_coe_sort Φ (fun ω => 1 / (Φ.card : ℝ) * f (A ∪ Rset τ fun i => (ω i).1))]
      refine sum_congr rfl fun ω _ => ?_
      congr 2
      have := hQR ω.1 ω.2
      ext x; simp only [mem_union, mem_sdiff]
      constructor
      · rintro ((h | h) | ⟨h, -⟩)
        · exact Or.inl h
        · exact Or.inr (this h)
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · by_cases h' : x ∈ QI
          · exact Or.inl (Or.inr h')
          · exact Or.inr ⟨h, h'⟩
    rw [hsumR] at hml
    have hsumQ : ∑ ω ∈ Φ, f (A ∪ Qof τ J0 (markedSet J0 ω)) = Φ.card * f (A ∪ QI) := by
      rw [sum_congr rfl fun ω hω => by rw [hΦQ ω hω], sum_const, nsmul_eq_mul]
    rw [hsumQ]
    have e1 : 1 - (1 - 1 / (2 * (lam : ℝ))) = 1 / (2 * lam) := by ring
    rw [e1] at hml
    have h1 := mul_le_mul_of_nonneg_left hml hΦpos.le
    rw [← mul_assoc (Φ.card : ℝ) (1 / (Φ.card : ℝ)), mul_one_div_cancel hΦpos.ne', one_mul] at h1
    nlinarith
  -- Step C: sum over the fibers
  have stepC : 1 / (2 * lam) * ∑ ω, f (A ∪ Qof τ J0 (markedSet J0 ω)) ≤
      ∑ ω : Fin s → Fin lam × Bool, f (A ∪ Rset τ fun i => (ω i).1) := by
    rw [← sum_fiberwise univ (markedSet J0) (fun ω => f (A ∪ Qof τ J0 (markedSet J0 ω))),
      ← sum_fiberwise univ (markedSet J0) (fun ω => f (A ∪ Rset τ fun i => (ω i).1)), mul_sum]
    exact sum_le_sum fun I0 _ => stepB I0
  have hE : ∑ ω : Fin s → Fin lam × Bool, Pw ω * f (A ∪ Rset τ fun i => (ω i).1) =
      expect fun J => f (A ∪ Rset τ J) := by
    rw [← mul_sum, sum_fst (fun J => f (A ∪ Rset τ J))]
    simp only [Pw, expect, hN]
    rw [mul_pow]
    field_simp
  have hA2 : ∑ ω, Pw ω * f (A ∪ Qof τ J0 (markedSet J0 ω)) =
      1 / N * ∑ ω, f (A ∪ Qof τ J0 (markedSet J0 ω)) := by rw [mul_sum]
  have hR2 : ∑ ω : Fin s → Fin lam × Bool, Pw ω * f (A ∪ Rset τ fun i => (ω i).1) =
      1 / N * ∑ ω : Fin s → Fin lam × Bool, f (A ∪ Rset τ fun i => (ω i).1) := by rw [mul_sum]
  rw [hA2] at stepA
  rw [hR2] at hE
  have hC' := mul_le_mul_of_nonneg_left stepC (by positivity : (0 : ℝ) ≤ 1 / N)
  have hfP := hf0 (A ∪ P0)
  have h2l : (0 : ℝ) < 2 * lam := by positivity
  -- combine
  have key : 1 / (2 * lam) * (1 / (2 * lam) * f (A ∪ P0)) ≤ expect fun J => f (A ∪ Rset τ J) := by
    rw [← hE]
    calc 1 / (2 * lam) * (1 / (2 * lam) * f (A ∪ P0))
        ≤ 1 / (2 * lam) * (1 / N * ∑ ω, f (A ∪ Qof τ J0 (markedSet J0 ω))) :=
          mul_le_mul_of_nonneg_left stepA (by positivity)
      _ = 1 / N * (1 / (2 * lam) * ∑ ω, f (A ∪ Qof τ J0 (markedSet J0 ω))) := by ring
      _ ≤ _ := hC'
  have e : f (A ∪ P0) = (2 * lam : ℝ) ^ 2 * (1 / (2 * lam) * (1 / (2 * lam) * f (A ∪ P0))) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left key (by positivity)

end Outcome

end Matchoid

end

end MatchoidFPT
