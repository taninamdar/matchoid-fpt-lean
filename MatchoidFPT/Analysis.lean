module

public import MatchoidFPT.Search

@[expose] public section

namespace MatchoidFPT

/-!
# Analysis of the final state of a good branch (Lemmas 5.1–5.5)
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} [Fintype α] {l : ℕ} (MM : Matchoid α l) (f : Finset α → ℝ) (d : ℕ) (δ : ℝ)

/-! ### Expectations over a uniform `J : Fin s → Fin λ` -/

section Expect

variable {s lam : ℕ} [NeZero lam]

lemma card_outcomes : (Fintype.card (Fin s → Fin lam) : ℝ) = (lam : ℝ) ^ s := by
  simp [Fintype.card_fun]

lemma lam_pow_pos : (0 : ℝ) < (lam : ℝ) ^ s := by
  have : (0 : ℝ) < lam := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne lam)
  positivity

lemma expect_add (X Y : (Fin s → Fin lam) → ℝ) :
    expect (fun J => X J + Y J) = expect X + expect Y := by
  simp [expect, sum_add_distrib, add_div]

lemma expect_sub (X Y : (Fin s → Fin lam) → ℝ) :
    expect (fun J => X J - Y J) = expect X - expect Y := by
  simp [expect, sum_sub_distrib, sub_div]

lemma expect_sum {ι : Type*} (T : Finset ι) (X : ι → (Fin s → Fin lam) → ℝ) :
    expect (fun J => ∑ i ∈ T, X i J) = ∑ i ∈ T, expect (X i) := by
  simp only [expect]; rw [sum_comm, sum_div]

lemma expect_mono {X Y : (Fin s → Fin lam) → ℝ} (h : ∀ J, X J ≤ Y J) : expect X ≤ expect Y :=
  div_le_div_of_nonneg_right (sum_le_sum fun J _ => h J) lam_pow_pos.le

lemma expect_const (c : ℝ) : expect (fun (_ : Fin s → Fin lam) => c) = c := by
  simp only [expect, sum_const, card_univ, nsmul_eq_mul, card_outcomes]
  field_simp [lam_pow_pos.ne']

lemma expect_eq_sum_mul (X : (Fin s → Fin lam) → ℝ) :
    expect X = ∑ J, 1 / (lam : ℝ) ^ s * X J := by
  simp only [expect, ← mul_sum]; ring

lemma expect_nonneg {X : (Fin s → Fin lam) → ℝ} (h : ∀ J, 0 ≤ X J) : 0 ≤ expect X :=
  div_nonneg (sum_nonneg fun J _ => h J) lam_pow_pos.le

/-- `Pr[J_i = j] = 1/λ`, independently of a function of the other coordinates. -/
lemma expect_coord (i : Fin s) (j : Fin lam) (F : (Fin s → Fin lam) → ℝ)
    (hF : ∀ J v, F (Function.update J i v) = F J) :
    expect (fun J => if J i = j then F J else 0) = 1 / lam * expect F := by
  have h := sum_ite_coord_eq i j F hF
  have hl : (lam : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne lam
  simp only [expect]
  rw [← h]; field_simp

end Expect

/-! ### Random solutions -/

section RandomSets

variable {s lam : ℕ}

lemma mem_Rset {σ : Fin s → Fin lam → Option α} {J : Fin s → Fin lam} {x : α} :
    x ∈ Rset σ J ↔ ∃ i, σ i (J i) = some x := by
  simp [Rset, Option.mem_toFinset]

lemma mem_Rminus {σ : Fin s → Fin lam → Option α} {i : Fin s} {J : Fin s → Fin lam} {x : α} :
    x ∈ Rminus σ i J ↔ ∃ a, a ≠ i ∧ σ a (J a) = some x := by
  simp [Rminus, Option.mem_toFinset]

lemma Rset_eq_union (σ : Fin s → Fin lam → Option α) (i : Fin s) (J : Fin s → Fin lam) :
    Rset σ J = (σ i (J i)).toFinset ∪ Rminus σ i J := by
  ext x
  simp only [mem_Rset, mem_union, Option.mem_toFinset, Option.mem_def, mem_Rminus]
  constructor
  · rintro ⟨a, ha⟩
    by_cases h : a = i
    · subst h; exact Or.inl ha
    · exact Or.inr ⟨a, h, ha⟩
  · rintro (h | ⟨a, -, ha⟩)
    · exact ⟨i, h⟩
    · exact ⟨a, ha⟩

lemma Rminus_update (σ : Fin s → Fin lam → Option α) (i : Fin s) (J : Fin s → Fin lam)
    (v : Fin lam) : Rminus σ i (Function.update J i v) = Rminus σ i J := by
  ext x
  simp only [mem_Rminus]
  constructor
  · rintro ⟨a, ha, h⟩; exact ⟨a, ha, by rwa [Function.update_of_ne ha] at h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨a, ha, by rwa [Function.update_of_ne ha]⟩

lemma Rminus_upd (σ : Fin s → Fin lam → Option α) (i : Fin s) (j : Fin lam) (y : α)
    (J : Fin s → Fin lam) : Rminus (upd σ i j y) i J = Rminus σ i J := by
  ext x
  simp only [mem_Rminus, upd_apply]
  constructor
  · rintro ⟨a, ha, h⟩; exact ⟨a, ha, by rwa [if_neg (fun h' => ha h'.1)] at h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨a, ha, by rwa [if_neg (fun h' => ha h'.1)]⟩

/-- **Observation 5.1.** Writing `y` on the empty ticket `j` of slot `i` increases
`E[g(R)]` by `η · w(y)`. -/
lemma expect_upd [NeZero lam] (A : Finset α) (σ : Fin s → Fin lam → Option α) (i : Fin s)
    (j : Fin lam) (y : α) (hσ : σ i j = none) :
    expect (fun J => f (A ∪ Rset (upd σ i j y) J)) - expect (fun J => f (A ∪ Rset σ J)) =
      1 / lam * weight f A σ i y := by
  rw [← expect_sub]
  unfold weight
  rw [← expect_coord i j _ (fun J v => by rw [Rminus_update])]
  congr 1
  funext J
  rw [Rset_eq_union (upd σ i j y) i J, Rset_eq_union σ i J, Rminus_upd]
  by_cases hJ : J i = j
  · rw [if_pos hJ, hJ, hσ]
    simp only [upd_apply, and_self, if_true, Option.toFinset_some, Option.toFinset_none,
      empty_union]
    unfold marginal
    congr 2
    ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
  · rw [if_neg hJ]
    simp only [upd_apply, true_and, if_neg hJ, sub_self]

end RandomSets

lemma submodular_union_left {f : Finset α → ℝ} (hf : Submodular f) (B : Finset α) :
    Submodular fun S => f (B ∪ S) := by
  intro S T
  have h1 : B ∪ (S ∪ T) = (B ∪ S) ∪ (B ∪ T) := by
    ext x; simp only [mem_union]; tauto
  have h2 : B ∪ (S ∩ T) = (B ∪ S) ∩ (B ∪ T) := by
    ext x; simp only [mem_union, mem_inter]; tauto
  simp only [h1, h2]
  exact hf _ _

lemma inclProb_uniform {s lam : ℕ} [NeZero lam] (Q : (Fin s → Fin lam) → Finset α) (x : α) :
    inclProb (fun _ => 1 / (lam : ℝ) ^ s) Q x = expect fun J => if x ∈ Q J then 1 else 0 := by
  unfold inclProb
  rw [expect_eq_sum_mul]
  refine sum_congr rfl fun J _ => ?_
  split_ifs <;> simp

lemma sum_uniform {s lam : ℕ} [NeZero lam] : ∑ _J : Fin s → Fin lam, 1 / (lam : ℝ) ^ s = 1 := by
  have := expect_const (s := s) (lam := lam) 1
  rw [expect_eq_sum_mul] at this
  simpa using this

/-- If every element is the entry of at most one ticket, every element lies in the random
solution with probability at most `1/λ`, and exactly `1/λ` if it is an entry. -/
lemma inclProb_Rset {s lam : ℕ} [NeZero lam] (σ : Fin s → Fin lam → Option α)
    (huniq : ∀ i j i' j' y, σ i j = some y → σ i' j' = some y → i' = i ∧ j' = j) (x : α) :
    inclProb (fun _ => 1 / (lam : ℝ) ^ s) (Rset σ) x ≤ 1 / lam ∧
      ∀ i j, σ i j = some x → inclProb (fun _ => 1 / (lam : ℝ) ^ s) (Rset σ) x = 1 / lam := by
  rw [inclProb_uniform]
  have hcoord : ∀ i j, σ i j = some x → (expect fun J => if x ∈ Rset σ J then (1 : ℝ) else 0)
      = 1 / lam := by
    intro i j h
    have e : (fun J => if x ∈ Rset σ J then (1 : ℝ) else 0) =
        fun J => if J i = j then (fun _ => (1 : ℝ)) J else 0 := by
      funext J
      by_cases hJ : J i = j
      · rw [if_pos (mem_Rset.mpr ⟨i, hJ ▸ h⟩), if_pos hJ]
      · rw [if_neg hJ, if_neg]
        intro hx
        obtain ⟨a, ha⟩ := mem_Rset.mp hx
        obtain ⟨rfl, h2⟩ := huniq i j a (J a) x h ha
        exact hJ h2
    rw [e, expect_coord i j _ (fun _ _ => rfl), expect_const, mul_one]
  refine ⟨?_, hcoord⟩
  by_cases hx : ∃ i j, σ i j = some x
  · obtain ⟨i, j, h⟩ := hx
    rw [hcoord i j h]
  · push Not at hx
    have e : (fun J => if x ∈ Rset σ J then (1 : ℝ) else 0) = fun _ => 0 := by
      funext J
      rw [if_neg]
      intro h
      obtain ⟨a, ha⟩ := mem_Rset.mp h
      exact hx a _ ha
    rw [e, expect_const]
    positivity

/-- The recurrence of Lemma 5.3: from `λ(V_{r+1} - V_r) ≥ L - V_{r+1}` and `V_0 ≥ 0`, we get
`V_λ ≥ (1 - (λ/(λ+1))^λ) L`. -/
lemma recurrence (lam : ℕ) (V : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hV0 : 0 ≤ V 0)
    (h : ∀ r < lam, L - V (r + 1) ≤ lam * (V (r + 1) - V r)) :
    (1 - ((lam : ℝ) / (lam + 1)) ^ lam) * L ≤ V lam := by
  have hc0 : (0 : ℝ) ≤ lam / (lam + 1) := by positivity
  have key : ∀ r ≤ lam, L - V r ≤ ((lam : ℝ) / (lam + 1)) ^ r * (L - V 0) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have h2 := h r (by omega)
      have hpos : (0 : ℝ) < lam + 1 := by positivity
      have h3 : L - V (r + 1) ≤ (lam : ℝ) / (lam + 1) * (L - V r) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; nlinarith
      calc L - V (r + 1) ≤ (lam : ℝ) / (lam + 1) * (L - V r) := h3
        _ ≤ (lam : ℝ) / (lam + 1) * (((lam : ℝ) / (lam + 1)) ^ r * (L - V 0)) :=
            mul_le_mul_of_nonneg_left h1 hc0
        _ = _ := by ring
  have := key lam le_rfl
  have hp : 0 ≤ ((lam : ℝ) / (lam + 1)) ^ lam := pow_nonneg hc0 _
  nlinarith

/-! ### The final state of a good branch -/

section Final

variable {s lam : ℕ} [NeZero s] [NeZero lam] {A : Finset α} {hA : MM.Feasible A}
  {o : Fin s → α} {τ : Fin s → Fin lam → Option α}

/-- The final state `τ` of a good branch. -/
def IsFinal (A : Finset α) (hA : MM.Feasible A) (o : Fin s → α)
    (τ : Fin s → Fin lam → Option α) : Prop :=
  pre τ (s * lam) = τ ∧ ∀ n < s * lam, MM.Pupd f d δ A hA o τ n

variable {MM f d δ}

lemma IsFinal.entry (hF : MM.IsFinal f d δ A hA o τ) {i : Fin s} {j : Fin lam} {y : α}
    (h : τ i j = some y) :
    (∀ a, o a ≠ y) ∧ MM.Addable A y ∧ ∀ i' j', τ i' j' = some y → i' = i ∧ j' = j :=
  inv_entries MM f d δ hF.1 hF.2 h

lemma IsFinal.full (hF : MM.IsFinal f d δ A hA o τ) (i : Fin s) (j : Fin lam) :
    ∃ y, τ i j = some y := by
  obtain ⟨y, hy, -⟩ := hF.2 _ (idx_lt i j)
  obtain ⟨e1, e2⟩ := slot_round_of_idx (lam := lam) i j
  rw [e1, e2] at hy
  exact ⟨y, hy⟩

lemma pre_some {N : ℕ} {i : Fin s} {j : Fin lam} {y : α} (h : pre τ N i j = some y) :
    τ i j = some y := by
  simp only [pre] at h; split_ifs at h; exact h

lemma IsFinal.uniq_pre (hF : MM.IsFinal f d δ A hA o τ) (N : ℕ) :
    ∀ i j i' j' y, pre τ N i j = some y → pre τ N i' j' = some y → i' = i ∧ j' = j :=
  fun _ _ _ _ _ h h' => (hF.entry (pre_some h)).2.2 _ _ (pre_some h')

lemma IsFinal.pre_succ (hF : MM.IsFinal f d δ A hA o τ) {n : ℕ} (hn : n < s * lam) {y : α}
    (hy : τ (slotOf n) (roundOf s n) = some y) :
    pre τ (n + 1) = upd (pre τ n) (slotOf n) (roundOf s n) y ∧
      pre τ n (slotOf n) (roundOf s n) = none := by
  have hidx := idx_slot_round (lam := lam) (s := s) hn
  refine ⟨?_, pre_apply_ge hidx.ge⟩
  funext i' j'
  rw [upd_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [pre_apply_lt (by omega), hy]
  · simp only [pre]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      have : j'.val * s + i'.val = n := by omega
      rw [← hidx] at this
      exact h ⟨(idx_inj this).1, (idx_inj this).2⟩
    · omega
    · rfl

/-- `V_n = E[g(R)]` after `n` updates. -/
def Vn (f : Finset α → ℝ) (A : Finset α) (τ : Fin s → Fin lam → Option α) (n : ℕ) : ℝ :=
  expect fun J => f (A ∪ Rset (pre τ n) J)

lemma IsFinal.Vn_succ (hF : MM.IsFinal f d δ A hA o τ) {n : ℕ} (hn : n < s * lam) {y : α}
    (hy : τ (slotOf n) (roundOf s n) = some y) :
    Vn f A τ (n + 1) - Vn f A τ n = 1 / lam * weight f A (pre τ n) (slotOf n) y := by
  obtain ⟨h1, h2⟩ := hF.pre_succ hn hy
  unfold Vn
  rw [h1]
  exact expect_upd f A _ _ _ y h2

lemma Rset_pre_zero (J : Fin s → Fin lam) : Rset (pre τ 0) J = ∅ := by
  ext x; simp [mem_Rset, pre]

lemma Rminus_subset_pre {n N : ℕ} (hnN : n ≤ N) (i : Fin s) (J : Fin s → Fin lam) :
    Rminus (pre τ n) i J ⊆ Rset (pre τ N) J := by
  intro x hx
  obtain ⟨a, -, ha⟩ := mem_Rminus.mp hx
  refine mem_Rset.mpr ⟨a, ?_⟩
  simp only [pre] at ha ⊢
  split_ifs at ha with h
  rw [if_pos (by omega)]; exact ha

lemma IsFinal.o_notMem_Rset (hF : MM.IsFinal f d δ A hA o τ) (N : ℕ) (i : Fin s)
    (J : Fin s → Fin lam) : o i ∉ Rset (pre τ N) J := by
  intro h
  obtain ⟨a, ha⟩ := mem_Rset.mp h
  exact (hF.entry (pre_some ha)).1 i rfl

/-- One round of **Lemma 5.3(b)**: `λ (V_{r+1} - V_r) ≥ (1 - η) g(O) - V_{r+1}`. -/
lemma IsFinal.round (hF : MM.IsFinal f d δ A hA o τ) (hf : Submodular f) (hf0 : ∀ S, 0 ≤ f S)
    (O : Finset α) (hoA : ∀ a, o a ∉ A) (ho_inj : Function.Injective o)
    (hAO : A ∪ univ.image o = O) {r : ℕ} (hr : r < lam) :
    (1 - 1 / lam) * f O - Vn f A τ ((r + 1) * s) ≤
      lam * (Vn f A τ ((r + 1) * s) - Vn f A τ (r * s)) := by
  have hl : (0 : ℝ) < lam := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne lam)
  set N := (r + 1) * s
  set R' := fun J => Rset (pre τ N) J
  -- telescoping over the slots of round `r`
  have htel : Vn f A τ N - Vn f A τ (r * s) =
      ∑ i : Fin s, (Vn f A τ (r * s + i.val + 1) - Vn f A τ (r * s + i.val)) := by
    rw [Fin.sum_univ_eq_sum_range (fun m => Vn f A τ (r * s + m + 1) - Vn f A τ (r * s + m))]
    have := sum_range_sub (fun m => Vn f A τ (r * s + m)) s
    simp only [← add_assoc, add_zero] at this
    rw [this]
    simp only [N]; ring_nf
  have hstep : ∀ i : Fin s, 1 / lam * expect (fun J => marginal f (o i) (A ∪ R' J)) ≤
      Vn f A τ (r * s + i.val + 1) - Vn f A τ (r * s + i.val) := by
    intro i
    set n := r * s + i.val
    have hn : n < s * lam := by
      have := idx_lt i (⟨r, hr⟩ : Fin lam); simpa [n, mul_comm] using this
    obtain ⟨e1, -⟩ := slot_round_of_idx (s := s) i (⟨r, hr⟩ : Fin lam)
    have e1' : slotOf (s := s) n = i := by simpa [n] using e1
    obtain ⟨y, hy, -, -, hw, -, -⟩ := hF.2 n hn
    rw [hF.Vn_succ hn hy, e1']
    rw [e1'] at hw
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hw) (by positivity)
    unfold weight
    refine expect_mono fun J => ?_
    have hsub : A ∪ Rminus (pre τ n) i J ⊆ A ∪ R' J :=
      union_subset_union (subset_refl _) (Rminus_subset_pre (by simp [n, N]; nlinarith [i.isLt]) i J)
    refine marginal_antitone hf hsub ?_
    rw [mem_union, not_or]
    exact ⟨hoA i, hF.o_notMem_Rset N i J⟩
  have hsum : 1 / lam * expect (fun J => ∑ i : Fin s, marginal f (o i) (A ∪ R' J)) ≤
      Vn f A τ N - Vn f A τ (r * s) := by
    rw [htel, expect_sum, mul_sum]
    exact sum_le_sum fun i _ => hstep i
  have hle : expect (fun J => f (O ∪ R' J)) - Vn f A τ N ≤
      expect (fun J => ∑ i : Fin s, marginal f (o i) (A ∪ R' J)) := by
    unfold Vn
    rw [← expect_sub]
    refine expect_mono fun J => ?_
    have h := le_add_sum_marginal hf (A ∪ R' J) (univ.image o)
    rw [sum_image (fun a _ b _ h => ho_inj h)] at h
    have e : (A ∪ R' J) ∪ univ.image o = O ∪ R' J := by
      rw [← hAO]; ext x; simp only [mem_union]; tauto
    rw [e] at h
    simp only [R'] at h ⊢
    linarith
  have hlemma : (1 - 1 / lam) * f O ≤ expect (fun J => f (O ∪ R' J)) := by
    have hπ : ∀ x ∈ (univ : Finset α), (0 : ℝ) ≤ inclProb (fun _ => 1 / (lam : ℝ) ^ s) R' x ∧
        inclProb (fun _ => 1 / (lam : ℝ) ^ s) R' x ≤ 1 / lam := fun x _ =>
      ⟨sum_nonneg fun J _ => by split_ifs <;> positivity,
        (inclProb_Rset (pre τ N) (hF.uniq_pre N) x).1⟩
    have := marginal_lemma (fun _ => 1 / (lam : ℝ) ^ s) (fun _ => by positivity) sum_uniform
      (submodular_union_left hf O) (fun S => hf0 _) univ R' (fun _ => subset_univ _)
      (by positivity : (0 : ℝ) ≤ 1 / lam) hπ
    rw [expect_eq_sum_mul]
    simpa using this
  have h1 := mul_le_mul_of_nonneg_left hsum hl.le
  rw [← mul_assoc, mul_one_div_cancel hl.ne', one_mul] at h1
  linarith

/-- **Lemma 5.3(b).** `E[g(R)] ≥ (1 - (λ/(λ+1))^λ) (1 - η) g(O)` for the final state. -/
lemma IsFinal.progress (hF : MM.IsFinal f d δ A hA o τ) (hf : Submodular f)
    (hf0 : ∀ S, 0 ≤ f S) (O : Finset α) (hoA : ∀ a, o a ∉ A) (ho_inj : Function.Injective o)
    (hAO : A ∪ univ.image o = O) (hlam : 1 ≤ lam) :
    (1 - ((lam : ℝ) / (lam + 1)) ^ lam) * ((1 - 1 / lam) * f O) ≤
      expect fun J => f (A ∪ Rset τ J) := by
  have hl : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hL : 0 ≤ (1 - 1 / (lam : ℝ)) * f O := by
    have : 1 / (lam : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hl
    exact mul_nonneg (by linarith) (hf0 O)
  have hV0 : 0 ≤ Vn f A τ (0 * s) := by
    unfold Vn; simp only [zero_mul, Rset_pre_zero, union_empty]; rw [expect_const]; exact hf0 A
  have h := recurrence lam (fun r => Vn f A τ (r * s)) _ hL hV0
    (fun r hr => hF.round hf hf0 O hoA ho_inj hAO hr)
  have e : Vn f A τ (lam * s) = expect fun J => f (A ∪ Rset τ J) := by
    unfold Vn; rw [mul_comm, hF.1]
  simpa [e] using h

/-! ### Feasibility (Lemma 5.2(ii) and Corollary 5.4) -/

lemma shadow_eq_insert (σ : Fin s → Fin lam → Option α) (i : Fin s) (J : Fin s → Fin lam) :
    shadow o σ J = insert ((σ i (J i)).getD (o i)) (shadowMinus o σ i J) := by
  ext x
  simp only [shadow, shadowMinus, mem_image, mem_univ, true_and, mem_insert, mem_erase, and_true]
  constructor
  · rintro ⟨a, rfl⟩
    by_cases h : a = i
    · subst h; exact Or.inl rfl
    · exact Or.inr ⟨a, h, rfl⟩
  · rintro (rfl | ⟨a, -, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨a, rfl⟩

lemma shadowMinus_upd (σ : Fin s → Fin lam → Option α) (i : Fin s) (j : Fin lam) (y : α)
    (J : Fin s → Fin lam) : shadowMinus o (upd σ i j y) i J = shadowMinus o σ i J := by
  ext x
  simp only [shadowMinus, mem_image, mem_erase, upd_apply]
  constructor
  · rintro ⟨a, ⟨ha, h0⟩, h⟩; exact ⟨a, ⟨ha, h0⟩, by rwa [if_neg (fun h' => ha h'.1)] at h⟩
  · rintro ⟨a, ⟨ha, h0⟩, h⟩; exact ⟨a, ⟨ha, h0⟩, by rwa [if_neg (fun h' => ha h'.1)]⟩

lemma shadowMinus_update (σ : Fin s → Fin lam → Option α) (i : Fin s) (J : Fin s → Fin lam)
    (v : Fin lam) : shadowMinus o σ i (Function.update J i v) = shadowMinus o σ i J := by
  ext x
  simp only [shadowMinus, mem_image, mem_erase]
  constructor
  · rintro ⟨a, ⟨ha, h1⟩, h⟩; exact ⟨a, ⟨ha, h1⟩, by rwa [Function.update_of_ne ha] at h⟩
  · rintro ⟨a, ⟨ha, h1⟩, h⟩; exact ⟨a, ⟨ha, h1⟩, by rwa [Function.update_of_ne ha]⟩

/-- The event of Lemma 5.2(ii) at update `n`: `H` is feasible before and infeasible after. -/
def badEvent (A : Finset α) (hA : MM.Feasible A) (o : Fin s → α)
    (τ : Fin s → Fin lam → Option α) (n : ℕ) (J : Fin s → Fin lam) : Prop :=
  (MM.residual A hA s).Feasible (shadow o (pre τ n) J) ∧
    ¬ (MM.residual A hA s).Feasible (shadow o (pre τ (n + 1)) J)

/-- **Lemma 5.2(ii).** -/
lemma IsFinal.bad_prob (hF : MM.IsFinal f d δ A hA o τ) {n : ℕ} (hn : n < s * lam) :
    expect (fun J => if MM.badEvent A hA o τ n J then (1 : ℝ) else 0) ≤ 1 / lam * δ := by
  obtain ⟨y, hy, hyO, -, -, hμ, -⟩ := hF.2 n hn
  set i := slotOf (s := s) n
  set j := roundOf (lam := lam) s n
  obtain ⟨h1, h2⟩ := hF.pre_succ hn hy
  set μ := shadowDist A hA o (pre τ n) i
  have hind : ∀ J, (if MM.badEvent A hA o τ n J then (1 : ℝ) else 0) ≤
      if J i = j then (if (μ.Z J).Blocks y then 1 else 0) else 0 := by
    intro J
    by_cases hbad : MM.badEvent A hA o τ n J
    · obtain ⟨hb1, hb2⟩ := hbad
      rw [h1, shadow_eq_insert _ i J, shadowMinus_upd] at hb2
      rw [shadow_eq_insert _ i J] at hb1
      by_cases hJ : J i = j
      · rw [hJ, upd_apply, if_pos ⟨rfl, rfl⟩, Option.getD_some] at hb2
        rw [hJ, h2, Option.getD_none] at hb1
        have hyB : y ∉ shadowMinus o (pre τ n) i J := by
          intro hyB
          obtain ⟨a, ha, he⟩ := mem_image.mp hyB
          cases hσ : pre τ n a (J a) with
          | none => rw [hσ, Option.getD_none] at he; exact hyO a he
          | some z =>
            rw [hσ, Option.getD_some] at he
            subst he
            exact (mem_erase.mp ha).1 ((hF.entry hy).2.2 a (J a) (pre_some hσ)).1
        have hZ : μ.Z J = trace (shadowMinus o (pre τ n) i J)
            (hb1.subset (subset_insert _ _)) := by
          simp only [μ, shadowDist, dif_pos hb1]
        rw [if_pos (show MM.badEvent A hA o τ n J from ⟨by rwa [shadow_eq_insert _ i J, hJ, h2],
          by rwa [h1, shadow_eq_insert _ i J, shadowMinus_upd, hJ, upd_apply,
            if_pos ⟨rfl, rfl⟩]⟩), if_pos hJ, if_pos]
        rw [hZ]
        exact (not_not.mp (mt (feasible_insert_iff _ hyB).mpr hb2))
      · exfalso
        rw [upd_apply, if_neg (fun h => hJ h.2)] at hb2
        exact hb2 hb1
    · rw [if_neg hbad]; split_ifs <;> norm_num
  calc expect (fun J => if MM.badEvent A hA o τ n J then (1 : ℝ) else 0)
      ≤ expect (fun J => if J i = j then (if (μ.Z J).Blocks y then (1 : ℝ) else 0) else 0) :=
        expect_mono hind
    _ = 1 / lam * expect (fun J => if (μ.Z J).Blocks y then (1 : ℝ) else 0) := by
        refine expect_coord i j _ (fun J v => ?_)
        simp only [μ, shadowDist, shadowMinus_update]
        rfl
    _ = 1 / lam * μ.prob y := by
        congr 1
        rw [expect_eq_sum_mul]
        unfold Dist.prob
        refine sum_congr rfl fun J _ => ?_
        simp only [μ, shadowDist]
        split_ifs <;> simp
    _ ≤ 1 / lam * δ := mul_le_mul_of_nonneg_left hμ (by positivity)

lemma IsFinal.shadow_final (hF : MM.IsFinal f d δ A hA o τ) (J : Fin s → Fin lam) :
    shadow o (pre τ (s * lam)) J = Rset τ J := by
  rw [hF.1]
  ext x
  simp only [shadow, mem_image, mem_univ, true_and, mem_Rset]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨y, hy⟩ := hF.full a (J a)
    exact ⟨a, by rw [hy, Option.getD_some]⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [ha, Option.getD_some]⟩

lemma shadow_zero (J : Fin s → Fin lam) : shadow o (pre τ 0) J = univ.image o := by
  ext x; simp [shadow, pre]

/-- **Corollary 5.4.** `Pr[R infeasible] ≤ s δ`. -/
lemma IsFinal.infeasible_prob (hF : MM.IsFinal f d δ A hA o τ)
    (hO0 : (MM.residual A hA s).Feasible (univ.image o)) :
    expect (fun J => if (MM.residual A hA s).Feasible (Rset τ J) then (0 : ℝ) else 1) ≤
      s * δ := by
  have hunion : ∀ N J, (if (MM.residual A hA s).Feasible (shadow o (pre τ N) J) then (0 : ℝ)
      else 1) ≤ ∑ n ∈ range N, (if MM.badEvent A hA o τ n J then (1 : ℝ) else 0) := by
    intro N J
    induction N with
    | zero => rw [shadow_zero, if_pos hO0]; simp
    | succ N ih =>
      rw [sum_range_succ]
      by_cases h : (MM.residual A hA s).Feasible (shadow o (pre τ N) J)
      · by_cases h' : (MM.residual A hA s).Feasible (shadow o (pre τ (N + 1)) J)
        · rw [if_pos h']
          exact add_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
            (by split_ifs <;> norm_num)
        · rw [if_neg h', if_pos (show MM.badEvent A hA o τ N J from ⟨h, h'⟩)]
          have := sum_nonneg fun n (_ : n ∈ range N) =>
            (by split_ifs <;> norm_num : (0 : ℝ) ≤ if MM.badEvent A hA o τ n J then 1 else 0)
          linarith
      · rw [if_neg h] at ih
        have : (if (MM.residual A hA s).Feasible (shadow o (pre τ (N + 1)) J) then (0 : ℝ)
            else 1) ≤ 1 := by split_ifs <;> norm_num
        have h0 : (0 : ℝ) ≤ if MM.badEvent A hA o τ N J then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
  calc expect (fun J => if (MM.residual A hA s).Feasible (Rset τ J) then (0 : ℝ) else 1)
      ≤ expect (fun J => ∑ n ∈ range (s * lam),
          (if MM.badEvent A hA o τ n J then (1 : ℝ) else 0)) := by
        refine expect_mono fun J => ?_
        have := hunion (s * lam) J
        rwa [hF.shadow_final] at this
    _ = ∑ n ∈ range (s * lam), expect (fun J =>
          (if MM.badEvent A hA o τ n J then (1 : ℝ) else 0)) := expect_sum _ _
    _ ≤ ∑ n ∈ range (s * lam), 1 / (lam : ℝ) * δ :=
        sum_le_sum fun n hn => hF.bad_prob (mem_range.mp hn)
    _ = s * δ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        have : (lam : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne lam
        push_cast; field_simp

/-! ### Extracting a feasible solution (Lemma 5.5(b)) -/

/-- The slots on which `J` agrees with `J₀`. -/
def agree (J0 J : Fin s → Fin lam) : Finset (Fin s) := univ.filter fun i => J i = J0 i

/-- `Q = {τ_i(J₀ i) : J_i = J₀ i}`, the random solution of the state keeping only the
tickets `J₀ i`. -/
def keep0 (τ : Fin s → Fin lam → Option α) (J0 : Fin s → Fin lam) :
    Fin s → Fin lam → Option α :=
  fun i j => if j = J0 i then τ i j else none

lemma keep0_some {J0 : Fin s → Fin lam} {i : Fin s} {j : Fin lam} {y : α}
    (h : keep0 τ J0 i j = some y) : τ i j = some y ∧ j = J0 i := by
  simp only [keep0] at h; split_ifs at h with h1; exact ⟨h, h1⟩

lemma Rset_keep0_eq (J0 J : Fin s → Fin lam) :
    Rset (keep0 τ J0) J = (agree J0 J).biUnion fun i => (τ i (J0 i)).toFinset := by
  ext x
  simp only [mem_Rset, mem_biUnion, agree, mem_filter, mem_univ, true_and, Option.mem_toFinset,
    Option.mem_def, keep0]
  constructor
  · rintro ⟨i, h⟩
    split_ifs at h with h1
    exact ⟨i, h1, h1 ▸ h⟩
  · rintro ⟨i, h1, h⟩
    exact ⟨i, by rw [if_pos h1, h1, h]⟩

lemma Rset_keep0_subset (J0 J : Fin s → Fin lam) : Rset (keep0 τ J0) J ⊆ Rset τ J := by
  intro x hx
  obtain ⟨i, h⟩ := mem_Rset.mp hx
  exact mem_Rset.mpr ⟨i, (keep0_some h).1⟩

/-- Counting in a fiber: for `a ∉ I` and `v ≠ J₀ a`, a `1/(λ-1)` fraction of the outcomes `J`
with `agree J₀ J = I` has `J a = v`. -/
lemma fiber_count (J0 : Fin s → Fin lam) (I0 : Finset (Fin s)) {a : Fin s} (ha : a ∉ I0)
    {v : Fin lam} (hv : v ≠ J0 a) :
    (((univ.filter fun J => agree J0 J = I0).filter fun J => J a = v).card : ℝ) * (lam - 1) =
      (univ.filter fun J => agree J0 J = I0).card := by
  set Φ := univ.filter fun J : Fin s → Fin lam => agree J0 J = I0
  have hagree : ∀ J ∈ Φ, J a ≠ J0 a := by
    intro J hJ h
    have : a ∈ agree J0 J := by simp [agree, h]
    rw [(mem_filter.mp hJ).2] at this
    exact ha this
  have hswap : ∀ v' ≠ J0 a, (Φ.filter fun J => J a = v').card = (Φ.filter fun J => J a = v).card := by
    intro v' hv'
    let σ : (Fin s → Fin lam) → (Fin s → Fin lam) :=
      fun J => Function.update J a (Equiv.swap v' v (J a))
    have hσσ : ∀ J, σ (σ J) = J := by
      intro J; funext b; by_cases hb : b = a
      · subst hb; simp [σ]
      · simp [σ, Function.update_of_ne hb]
    have hσΦ : ∀ J ∈ Φ, σ J ∈ Φ := by
      intro J hJ
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← (mem_filter.mp hJ).2]
      ext b
      simp only [agree, mem_filter, mem_univ, true_and]
      by_cases hb : b = a
      · subst hb
        simp only [σ, Function.update_self]
        have hfix : Equiv.swap v' v (J0 b) = J0 b :=
          Equiv.swap_apply_of_ne_of_ne hv'.symm hv.symm
        constructor
        · intro h
          have := congrArg (Equiv.swap v' v) h
          rwa [Equiv.swap_apply_self, hfix] at this
        · intro h; rw [h, hfix]
      · simp only [σ, Function.update_of_ne hb]
    refine card_nbij' σ σ ?_ ?_ (fun J _ => hσσ J) (fun J _ => hσσ J)
    · intro J hJ
      simp only [coe_filter, Set.mem_setOf_eq] at hJ ⊢
      refine ⟨hσΦ J hJ.1, ?_⟩
      simp [σ, hJ.2]
    · intro J hJ
      simp only [coe_filter, Set.mem_setOf_eq] at hJ ⊢
      refine ⟨hσΦ J hJ.1, ?_⟩
      simp [σ, hJ.2]
  have hsum := card_eq_sum_card_fiberwise (f := fun J : Fin s → Fin lam => J a)
    (t := univ.erase (J0 a)) (s := Φ) (fun J hJ => by simpa using hagree J hJ)
  rw [hsum, sum_congr rfl fun v' hv' => hswap v' (mem_erase.mp hv').1, sum_const,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
  have : 1 ≤ lam := Nat.pos_of_ne_zero (NeZero.ne lam)
  push_cast [this]
  ring

lemma IsFinal.uniq (hF : MM.IsFinal f d δ A hA o τ) :
    ∀ i j i' j' y, τ i j = some y → τ i' j' = some y → i' = i ∧ j' = j :=
  fun _ _ _ _ _ h h' => (hF.entry h).2.2 _ _ h'

/-- The conditional step of **Lemma 5.5(b)**: on the outcomes `J` with a fixed set of slots
agreeing with `J₀`, `E[g(R)] ≥ (1 - 1/(λ-1)) g(Q) ≥ g(Q)/2`. -/
lemma IsFinal.fiber_bound (hF : MM.IsFinal f d δ A hA o τ) (hf : Submodular f)
    (hf0 : ∀ S, 0 ≤ f S) (hlam : 3 ≤ lam) (J0 : Fin s → Fin lam) (I0 : Finset (Fin s)) :
    1 / 2 * ∑ J ∈ univ.filter (fun J => agree J0 J = I0), f (A ∪ Rset (keep0 τ J0) J) ≤
      ∑ J ∈ univ.filter (fun J => agree J0 J = I0), f (A ∪ Rset τ J) := by
  set Φ := univ.filter fun J : Fin s → Fin lam => agree J0 J = I0 with hΦ
  rcases Φ.eq_empty_or_nonempty with h | hne
  · simp [h]
  set QI := I0.biUnion fun i => (τ i (J0 i)).toFinset
  have hQ : ∀ J ∈ Φ, Rset (keep0 τ J0) J = QI := fun J hJ => by
    rw [Rset_keep0_eq, (mem_filter.mp hJ).2]
  have hQR : ∀ J ∈ Φ, QI ⊆ Rset τ J := fun J hJ => hQ J hJ ▸ Rset_keep0_subset J0 J
  have hΦpos : (0 : ℝ) < Φ.card := by exact_mod_cast hne.card_pos
  have hl3 : (3 : ℝ) ≤ lam := by exact_mod_cast hlam
  -- inclusion probabilities in the fiber
  have hcount : ∀ x, ((Φ.filter fun J => x ∈ Rset τ J \ QI).card : ℝ) ≤ Φ.card / (lam - 1) := by
    intro x
    by_cases hex : ∃ J1 ∈ Φ, x ∈ Rset τ J1 \ QI
    · obtain ⟨J1, hJ1, hx1⟩ := hex
      obtain ⟨a, ha⟩ := mem_Rset.mp (mem_sdiff.mp hx1).1
      have haI : a ∉ I0 := by
        intro haI
        have : J1 a = J0 a := by
          have := (mem_filter.mp hJ1).2 ▸ haI
          simpa [agree] using this
        apply (mem_sdiff.mp hx1).2
        exact mem_biUnion.mpr ⟨a, haI, by rw [← this]; simpa using ha⟩
      have hja : J1 a ≠ J0 a := by
        intro h
        apply haI
        rw [← (mem_filter.mp hJ1).2]
        simp [agree, h]
      have hsub : (Φ.filter fun J => x ∈ Rset τ J \ QI) ⊆ Φ.filter fun J => J a = J1 a := by
        intro J hJ
        obtain ⟨hJΦ, hxJ⟩ := mem_filter.mp hJ
        obtain ⟨a', ha'⟩ := mem_Rset.mp (mem_sdiff.mp hxJ).1
        obtain ⟨rfl, h2⟩ := hF.uniq a (J1 a) a' (J a') x ha ha'
        exact mem_filter.mpr ⟨hJΦ, h2⟩
      have hc := fiber_count J0 I0 haI hja
      rw [← hΦ] at hc
      have hl1 : (0 : ℝ) < lam - 1 := by linarith
      rw [le_div_iff₀ hl1, ← hc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) hl1.le
    · push Not at hex
      have : (Φ.filter fun J => x ∈ Rset τ J \ QI) = ∅ :=
        filter_eq_empty_iff.mpr fun J hJ => hex J hJ
      rw [this, card_empty, Nat.cast_zero]
      exact div_nonneg hΦpos.le (by linarith)
  -- Lemma 2.5(i) on the fiber
  let P : Φ → ℝ := fun _ => 1 / Φ.card
  have hP0 : ∀ ω, 0 ≤ P ω := fun _ => by positivity
  have hP1 : ∑ ω, P ω = 1 := by
    simp only [P, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    field_simp
  have hπ : ∀ x ∈ (univ : Finset α), (0 : ℝ) ≤ inclProb P (fun ω => Rset τ ω.1 \ QI) x ∧
      inclProb P (fun ω => Rset τ ω.1 \ QI) x ≤ 1 / (lam - 1) := by
    intro x _
    have e : inclProb P (fun ω => Rset τ ω.1 \ QI) x =
        ((Φ.filter fun J => x ∈ Rset τ J \ QI).card : ℝ) / Φ.card := by
      unfold inclProb
      rw [Finset.sum_coe_sort Φ (fun J => if x ∈ Rset τ J \ QI then 1 / (Φ.card : ℝ) else 0),
        ← sum_filter, sum_const, nsmul_eq_mul]
      ring
    rw [e]
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hΦpos]
    have := hcount x
    calc ((Φ.filter fun J => x ∈ Rset τ J \ QI).card : ℝ) ≤ Φ.card / (lam - 1) := this
      _ = 1 / (lam - 1) * Φ.card := by ring
  have hml := marginal_lemma P hP0 hP1 (submodular_union_left hf (A ∪ QI)) (fun S => hf0 _)
    univ (fun ω => Rset τ ω.1 \ QI) (fun _ => subset_univ _)
    (by have : (0 : ℝ) < lam - 1 := by linarith
        positivity : (0 : ℝ) ≤ 1 / (lam - 1)) hπ
  simp only [zero_mul, zero_add, union_empty] at hml
  have hsumR : ∑ ω, P ω * f ((A ∪ QI) ∪ (Rset τ ω.1 \ QI)) =
      1 / Φ.card * ∑ J ∈ Φ, f (A ∪ Rset τ J) := by
    rw [mul_sum]
    rw [← Finset.sum_coe_sort Φ (fun J => 1 / (Φ.card : ℝ) * f (A ∪ Rset τ J))]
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
  have hsumQ : ∑ J ∈ Φ, f (A ∪ Rset (keep0 τ J0) J) = Φ.card * f (A ∪ QI) := by
    rw [sum_congr rfl fun J hJ => by rw [hQ J hJ], sum_const, nsmul_eq_mul]
  rw [hsumQ]
  have hhalf : 1 / 2 ≤ 1 - 1 / ((lam : ℝ) - 1) := by
    rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
    have : 1 / ((lam : ℝ) - 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have h1 := mul_le_mul_of_nonneg_left hml hΦpos.le
  rw [← mul_assoc (Φ.card : ℝ) (1 / (Φ.card : ℝ)), mul_one_div_cancel hΦpos.ne', one_mul] at h1
  have hfQ := hf0 (A ∪ QI)
  have h2 := mul_le_mul_of_nonneg_right hhalf (mul_nonneg hΦpos.le hfQ)
  nlinarith

/-- **Lemma 5.5(b).** Every outcome satisfies `g(R(J₀)) ≤ 2λ E[g(R)]`. -/
lemma IsFinal.extract (hF : MM.IsFinal f d δ A hA o τ) (hf : Submodular f)
    (hf0 : ∀ S, 0 ≤ f S) (hlam : 3 ≤ lam) (J0 : Fin s → Fin lam) :
    f (A ∪ Rset τ J0) ≤ 2 * lam * expect fun J => f (A ∪ Rset τ J) := by
  have hl : (0 : ℝ) < lam := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne lam)
  -- Step A: Lemma 2.5(ii) for the agreeing slots
  have huniq0 : ∀ i j i' j' y, keep0 τ J0 i j = some y → keep0 τ J0 i' j' = some y →
      i' = i ∧ j' = j := fun i j i' j' y h h' =>
    hF.uniq i j i' j' y (keep0_some h).1 (keep0_some h').1
  have hQP : ∀ J, Rset (keep0 τ J0) J ⊆ Rset τ J0 := by
    intro J x hx
    obtain ⟨i, h⟩ := mem_Rset.mp hx
    obtain ⟨h1, h2⟩ := keep0_some h
    exact mem_Rset.mpr ⟨i, h2 ▸ h1⟩
  have hπ : ∀ x ∈ Rset τ J0, 1 / (lam : ℝ) ≤ inclProb (fun _ => 1 / (lam : ℝ) ^ s)
      (Rset (keep0 τ J0)) x ∧ inclProb (fun _ => 1 / (lam : ℝ) ^ s)
      (Rset (keep0 τ J0)) x ≤ 1 / lam := by
    intro x hx
    obtain ⟨i, h⟩ := mem_Rset.mp hx
    have hk : keep0 τ J0 i (J0 i) = some x := by simp [keep0, h]
    rw [(inclProb_Rset _ huniq0 x).2 i (J0 i) hk]
    exact ⟨le_rfl, le_rfl⟩
  have hA' := marginal_lemma (fun _ => 1 / (lam : ℝ) ^ s) (fun _ => by positivity) sum_uniform
    (submodular_union_left hf A) (fun S => hf0 _) (Rset τ J0) (Rset (keep0 τ J0)) hQP le_rfl hπ
  simp only [union_empty] at hA'
  have hstepA : 1 / lam * f (A ∪ Rset τ J0) ≤ expect fun J => f (A ∪ Rset (keep0 τ J0) J) := by
    rw [expect_eq_sum_mul]
    have : 0 ≤ (1 - 1 / (lam : ℝ)) * f A := by
      have : 1 / (lam : ℝ) ≤ 1 := by
        rw [div_le_one hl]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne lam)
      exact mul_nonneg (by linarith) (hf0 A)
    linarith
  -- Step B: sum over the fibers of `agree J₀`
  have hstepB : 1 / 2 * (expect fun J => f (A ∪ Rset (keep0 τ J0) J)) ≤
      expect fun J => f (A ∪ Rset τ J) := by
    simp only [expect]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ lam_pow_pos.le
    rw [← sum_fiberwise univ (agree J0) (fun J => f (A ∪ Rset (keep0 τ J0) J)),
      ← sum_fiberwise univ (agree J0) (fun J => f (A ∪ Rset τ J)), mul_sum]
    exact sum_le_sum fun I0 _ => hF.fiber_bound hf hf0 hlam J0 I0
  have : f (A ∪ Rset τ J0) = lam * (1 / lam * f (A ∪ Rset τ J0)) := by field_simp
  rw [this]
  nlinarith

end Final

/-- **Lemmas 5.2–5.5 combined (Case 2 of the proof of Theorem 1.2).** The final state of a
good branch has an outcome `J` such that `A ∪ R(J)` is feasible, has size `|A| + s`, and has
value at least `(1 - 1/e - 2/λ) f(O)`. -/
theorem final_analysis {s lam : ℕ} [NeZero s] [NeZero lam] (A : Finset α) (hA : MM.Feasible A)
    (hf : Submodular f) (hf0 : ∀ S, 0 ≤ f S) {t : ℕ} (ht : MM.FreqLe' t)
    (hd : t * (s - 1) ≤ d) (hd0 : 0 < d) (hδ0 : 0 ≤ δ)
    (hδ : (s : ℝ) * δ ≤ 1 / (4 * (lam : ℝ) ^ 2)) (hlam : 3 ≤ lam)
    (O : Finset α) (hO : MM.Feasible O) (hAO : A ⊆ O) (o : Fin s → α)
    (ho_inj : Function.Injective o) (ho_mem : ∀ a, o a ∈ O ∧ o a ∉ A)
    (ho_surj : ∀ x ∈ O, x ∉ A → ∃ a, o a = x) (τ : Fin s → Fin lam → Option α)
    (hpre : pre τ (s * lam) = τ) (hP : ∀ n < s * lam, MM.Pupd f d δ A hA o τ n) :
    ∃ J, MM.Feasible (A ∪ Rset τ J) ∧ (A ∪ Rset τ J).card = A.card + s ∧
      (1 - Real.exp (-1) - 2 / lam) * f O ≤ f (A ∪ Rset τ J) := by
  have hF : MM.IsFinal f d δ A hA o τ := ⟨hpre, hP⟩
  have hl : (3 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hl0 : (0 : ℝ) < lam := by linarith
  have hoA : ∀ a, o a ∉ A := fun a => (ho_mem a).2
  have hAO' : A ∪ univ.image o = O := by
    ext x
    simp only [mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro (h | ⟨a, rfl⟩)
      · exact hAO h
      · exact (ho_mem a).1
    · intro hx
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr (ho_surj x hx hxA)
  -- the random solution
  have hRadd : ∀ J, ∀ x ∈ Rset τ J, MM.Addable A x := by
    intro J x hx
    obtain ⟨i, h⟩ := mem_Rset.mp hx
    exact (hF.entry h).2.1
  have hRcard : ∀ J, (Rset τ J).card = s := by
    intro J
    unfold Rset
    rw [card_biUnion]
    · have : ∀ i : Fin s, ((τ i (J i)).toFinset).card = 1 := by
        intro i
        obtain ⟨y, hy⟩ := hF.full i (J i)
        simp [hy]
      rw [sum_congr rfl fun i _ => this i]
      simp
    · intro i _ i' _ hii'
      rw [Function.onFun, disjoint_left]
      intro x hx hx'
      simp only [Option.mem_toFinset, Option.mem_def] at hx hx'
      exact hii' ((hF.uniq i (J i) i' (J i') x hx hx').1.symm)
  have hRA : ∀ J, Disjoint A (Rset τ J) := fun J =>
    disjoint_right.mpr fun x hx => (hRadd J x hx).1
  have hfeas : ∀ J, (MM.residual A hA s).Feasible (Rset τ J) ↔ MM.Feasible (A ∪ Rset τ J) :=
    fun J => residual_feasible_iff A hA s (hRadd J) (hRcard J).le
  have hO0 : (MM.residual A hA s).Feasible (univ.image o) := by
    rw [residual_feasible_iff A hA s, hAO']
    · exact hO
    · intro x hx
      obtain ⟨a, -, rfl⟩ := mem_image.mp hx
      exact ⟨hoA a, hO.subset (insert_subset (ho_mem a).1 hAO)⟩
    · exact card_image_le.trans (by simp)
  -- the three estimates
  set V := expect fun J => f (A ∪ Rset τ J)
  have hV0 : 0 ≤ V := expect_nonneg fun J => hf0 _
  have hprog := hF.progress hf hf0 O hoA ho_inj hAO' (by omega)
  have hratio := ratio_bound lam (by omega)
  have hinf := hF.infeasible_prob hO0
  have hext := hF.extract hf hf0 hlam
  -- `E[g(R) 1_F] ≥ (1 - 1/(2λ)) V`
  set X := expect fun J => if (MM.residual A hA s).Feasible (Rset τ J) then f (A ∪ Rset τ J) else 0
  have hX : (1 - 1 / (2 * lam)) * V ≤ X := by
    have h1 : V - X = expect fun J =>
        if (MM.residual A hA s).Feasible (Rset τ J) then 0 else f (A ∪ Rset τ J) := by
      rw [← expect_sub]; congr 1; funext J; split_ifs <;> ring
    have h2 : (expect fun J =>
        if (MM.residual A hA s).Feasible (Rset τ J) then (0 : ℝ) else f (A ∪ Rset τ J)) ≤
        2 * lam * V * expect fun J =>
          if (MM.residual A hA s).Feasible (Rset τ J) then (0 : ℝ) else 1 := by
      rw [show (2 * lam * V * expect fun J =>
          if (MM.residual A hA s).Feasible (Rset τ J) then (0 : ℝ) else 1) =
          expect (fun J => 2 * lam * V *
            (if (MM.residual A hA s).Feasible (Rset τ J) then (0 : ℝ) else 1)) by
        rw [expect_eq_sum_mul, expect_eq_sum_mul, mul_sum]
        exact sum_congr rfl fun J _ => by ring]
      refine expect_mono fun J => ?_
      split_ifs
      · simp
      · simpa using hext J
    have h3 : 2 * lam * V * (expect fun J =>
        if (MM.residual A hA s).Feasible (Rset τ J) then (0 : ℝ) else 1) ≤
        2 * lam * V * (1 / (4 * (lam : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (hinf.trans hδ) (by positivity)
    have h4 : 2 * (lam : ℝ) * V * (1 / (4 * (lam : ℝ) ^ 2)) = 1 / (2 * lam) * V := by
      field_simp; ring
    linarith
  -- `V ≥ (1 - 1/e - 1/(2λ)) (1 - 1/λ) f(O)`
  have hVbound : (1 - Real.exp (-1) - 1 / (2 * lam)) * ((1 - 1 / lam) * f O) ≤ V := by
    have hL : 0 ≤ (1 - 1 / (lam : ℝ)) * f O := by
      have : 1 / (lam : ℝ) ≤ 1 := by rw [div_le_one hl0]; linarith
      exact mul_nonneg (by linarith) (hf0 O)
    nlinarith
  have hrho := rho_bound lam hl
  have hfO := hf0 O
  have hgoal : (1 - Real.exp (-1) - 2 / lam) * f O ≤ X := by
    have h1 : (1 - Real.exp (-1) - 2 / lam) * f O ≤
        (1 - 1 / (2 * lam)) * (1 - 1 / lam) * (1 - Real.exp (-1) - 1 / (2 * lam)) * f O :=
      mul_le_mul_of_nonneg_right hrho hfO
    have h2 : 0 ≤ 1 - 1 / (2 * (lam : ℝ)) := by
      have : 1 / (2 * (lam : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have h3 := mul_le_mul_of_nonneg_left hVbound h2
    nlinarith
  -- some feasible outcome has value at least `X`
  have hX0 : 0 ≤ X := le_trans (mul_nonneg (by
      have : 1 / (2 * (lam : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith) hV0) hX
  by_contra hcon
  push Not at hcon
  have hall : ∀ J, (MM.residual A hA s).Feasible (Rset τ J) → f (A ∪ Rset τ J) < X := by
    intro J hJ
    by_contra h
    push Not at h
    exact absurd (lt_of_lt_of_le (hcon J ((hfeas J).mp hJ) (by rw [card_union_of_disjoint (hRA J),
      hRcard J])) (le_trans hgoal h)) (lt_irrefl _)
  have hex : ∃ J, (MM.residual A hA s).Feasible (Rset τ J) := by
    by_contra h
    push Not at h
    have : (expect fun J => if (MM.residual A hA s).Feasible (Rset τ J) then (0 : ℝ) else 1) = 1 := by
      rw [show (fun J => if (MM.residual A hA s).Feasible (Rset τ J) then (0 : ℝ) else 1) =
        fun _ => 1 from funext fun J => if_neg (h J)]
      exact expect_const 1
    have h4 : (s : ℝ) * δ ≤ 1 / (4 * (lam : ℝ) ^ 2) := hδ
    have h5 : 1 / (4 * (lam : ℝ) ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  obtain ⟨J1, hJ1⟩ := hex
  have hlt : (∑ J, if (MM.residual A hA s).Feasible (Rset τ J) then f (A ∪ Rset τ J) else 0) <
      ∑ J, if (MM.residual A hA s).Feasible (Rset τ J) then X else 0 := by
    refine sum_lt_sum (fun J _ => ?_) ⟨J1, mem_univ _, ?_⟩
    · split_ifs with h
      · exact (hall J h).le
      · exact le_rfl
    · rw [if_pos hJ1, if_pos hJ1]; exact hall J1 hJ1
  have hle : (∑ J : Fin s → Fin lam, if (MM.residual A hA s).Feasible (Rset τ J) then X else 0) ≤
      ∑ _J : Fin s → Fin lam, X :=
    sum_le_sum fun J _ => by split_ifs <;> linarith
  have hXdef : X * (lam : ℝ) ^ s = ∑ J, if (MM.residual A hA s).Feasible (Rset τ J)
      then f (A ∪ Rset τ J) else 0 := by
    simp only [X, expect]; field_simp [lam_pow_pos.ne']
  have hsumX : ∑ _J : Fin s → Fin lam, X = X * (lam : ℝ) ^ s := by
    rw [sum_const, card_univ, nsmul_eq_mul, card_outcomes]; ring
  linarith

end Matchoid

end

end MatchoidFPT
