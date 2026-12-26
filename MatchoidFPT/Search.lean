module

public import MatchoidFPT.Residual
public import MatchoidFPT.Prob

@[expose] public section

namespace MatchoidFPT

/-!
# The algorithm of Theorem 1.2 (Section 4) and its analysis (Section 5)

States: `τ : Fin s → Fin λ → Option α` (`none` is an empty ticket). The random outcome is a
uniform `J : Fin s → Fin λ`, and the random solution is `R = {τ i (J i)}`.
Update number `n` writes ticket `j = n / s` of slot `i = n % s` (round `j`, slot `i`).

* `Matchoid.fill`, `Matchoid.searchAux`: Algorithm 3 (`Search(A)` with nested `Fill`).
  `searchAux s A` is the finite set of solutions examined by `Search(A)` when
  `s = k - |A|`; the algorithm returns one of maximum value.
* `Matchoid.branch_exists`: Lemma 5.6 (the good branch).
* `Matchoid.final_analysis`: Lemmas 5.2–5.5 combined, for the final state of a good branch.
* `Matchoid.search_approx`: Theorem 1.2.
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} [Fintype α] {l : ℕ}

section Defs

variable {s lam : ℕ}

/-- The set of all entries of the state. -/
def entries (τ : Fin s → Fin lam → Option α) : Finset α :=
  univ.biUnion fun p : Fin s × Fin lam => (τ p.1 p.2).toFinset

/-- The domain `D`: elements of `U_A` that are not an entry of the state. -/
def domain (MM : Matchoid α l) (A : Finset α) (τ : Fin s → Fin lam → Option α) : Finset α :=
  univ.filter fun x => MM.Addable A x ∧ x ∉ entries τ

variable (MM : Matchoid α l) (f : Finset α → ℝ) (d : ℕ) (δ : ℝ)

/-- The procedure `Fill(τ, i, j)` of Algorithm 3, with `m` updates remaining.
`rec` is the recursive call `Search` on sets with one more element. -/
def fill [NeZero s] [NeZero lam] (rec : Finset α → Finset (Finset α)) (A : Finset α) :
    ℕ → (Fin s → Fin lam → Option α) → Finset (Finset α)
  | 0, τ => (univ.image fun J => A ∪ Rset τ J).filter MM.Feasible
  | m + 1, τ =>
    if hA : MM.Feasible A then
      ((MM.residual A hA s).rep d δ (MM.domain A τ) (weight f A τ (slotOf (s * lam - (m + 1))))).biUnion
        fun y => rec (insert y A) ∪
          fill rec A m (upd τ (slotOf (s * lam - (m + 1))) (roundOf s (s * lam - (m + 1))) y)
    else ∅

/-- `Search(A)` (Algorithm 3) with `s = k - |A|` slots: the set of examined solutions. -/
def searchAux [NeZero lam] : ℕ → Finset α → Finset (Finset α)
  | 0, A => {A}
  | s + 1, A => MM.fill (s := s + 1) (lam := lam) f d δ (searchAux s) A ((s + 1) * lam)
      (fun _ _ => none)

end Defs

/-! ### Objects of the analysis -/

section Analysis

variable {s lam : ℕ}

/-- The state after the first `n` updates of the branch that ends in `τ`. -/
def pre (τ : Fin s → Fin lam → Option α) (n : ℕ) : Fin s → Fin lam → Option α :=
  fun i j => if j.val * s + i.val < n then τ i j else none

/-- The shadow set `{H_a : a ≠ i}` (`H_a = Y_a` if nonempty, `o_a` otherwise). -/
def shadowMinus (o : Fin s → α) (τ : Fin s → Fin lam → Option α) (i : Fin s)
    (J : Fin s → Fin lam) : Finset α :=
  (univ.erase i).image fun a => (τ a (J a)).getD (o a)

/-- The shadow solution `H`. -/
def shadow (o : Fin s → α) (τ : Fin s → Fin lam → Option α) (J : Fin s → Fin lam) : Finset α :=
  univ.image fun a => (τ a (J a)).getD (o a)

variable {MM : Matchoid α l}

/-- The distribution `μ_{i,j}`: the trace of `B = {H_a : a ≠ i}` if `B + o_i` is feasible
(in `𝕄_{A,s}`), and the empty profile otherwise. -/
def shadowDist [NeZero lam] (A : Finset α) (hA : MM.Feasible A) (o : Fin s → α)
    (τ : Fin s → Fin lam → Option α) (i : Fin s) : Dist (MM.residual A hA s) where
  ι := Fin s → Fin lam
  p := fun _ => 1 / (lam : ℝ) ^ s
  nonneg := fun _ => by positivity
  sum_one := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    have : (lam : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne lam
    push_cast; field_simp
  Z := fun J =>
    if h : (MM.residual A hA s).Feasible (insert (o i) (shadowMinus o τ i J)) then
      trace (shadowMinus o τ i J) (h.subset (subset_insert _ _))
    else Profile.empty

variable (MM) (f : Finset α → ℝ) (d : ℕ) (δ : ℝ)

/-- The properties of update number `n` on the good branch ending in `τ` (Lemma 5.6 (i), (ii)):
it writes `y ∉ O` from the domain with `w(y) ≥ w(o_i)` and `μ_{i,j}[y] ≤ δ`. -/
def Pupd [NeZero s] [NeZero lam] (A : Finset α) (hA : MM.Feasible A) (o : Fin s → α)
    (τ : Fin s → Fin lam → Option α) (n : ℕ) : Prop :=
  ∃ y, τ (slotOf n) (roundOf s n) = some y ∧ (∀ a, o a ≠ y) ∧ y ∈ MM.domain A (pre τ n) ∧
    weight f A (pre τ n) (slotOf n) (o (slotOf n)) ≤ weight f A (pre τ n) (slotOf n) y ∧
    (shadowDist A hA o (pre τ n) (slotOf n)).prob y ≤ δ ∧
    y ∈ (MM.residual A hA s).rep d δ (MM.domain A (pre τ n)) (weight f A (pre τ n) (slotOf n))

/-! ### Update numbers -/

lemma slot_val [NeZero s] (n : ℕ) : (slotOf (s := s) n).val = n % s := by
  simp [slotOf]

lemma round_val [NeZero lam] {n : ℕ} (hn : n < s * lam) : (roundOf (lam := lam) s n).val = n / s := by
  simp only [roundOf, Fin.val_ofNat]
  apply Nat.mod_eq_of_lt
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h; simp at hn
  · exact (Nat.div_lt_iff_lt_mul h).mpr (by rw [mul_comm]; exact hn)

lemma idx_slot_round [NeZero s] [NeZero lam] {n : ℕ} (hn : n < s * lam) :
    (roundOf (lam := lam) s n).val * s + (slotOf (s := s) n).val = n := by
  rw [slot_val, round_val hn]; exact Nat.div_add_mod' n s

lemma idx_lt (i : Fin s) (j : Fin lam) : j.val * s + i.val < s * lam := by
  have h1 := i.isLt; have h2 := j.isLt
  calc j.val * s + i.val < j.val * s + s := by omega
    _ = (j.val + 1) * s := by ring
    _ ≤ lam * s := Nat.mul_le_mul_right _ h2
    _ = s * lam := mul_comm _ _

lemma idx_inj {i i' : Fin s} {j j' : Fin lam} (h : j.val * s + i.val = j'.val * s + i'.val) :
    i = i' ∧ j = j' := by
  have hi := i.isLt; have hi' := i'.isLt
  have h1 : (j.val * s + i.val) % s = i.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have h2 : (j'.val * s + i'.val) % s = i'.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi']
  have h3 : (j.val * s + i.val) / s = j.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
  have h4 : (j'.val * s + i'.val) / s = j'.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi', zero_add]
  exact ⟨Fin.ext (by rw [← h1, ← h2, h]), Fin.ext (by rw [← h3, ← h4, h])⟩

lemma slot_round_of_idx [NeZero s] [NeZero lam] (i : Fin s) (j : Fin lam) :
    slotOf (s := s) (j.val * s + i.val) = i ∧ roundOf (lam := lam) s (j.val * s + i.val) = j :=
  idx_inj (idx_slot_round (idx_lt i j))

lemma pre_apply_lt {τ : Fin s → Fin lam → Option α} {n : ℕ} {i : Fin s} {j : Fin lam}
    (h : j.val * s + i.val < n) : pre τ n i j = τ i j := by simp [pre, h]

lemma pre_apply_ge {τ : Fin s → Fin lam → Option α} {n : ℕ} {i : Fin s} {j : Fin lam}
    (h : n ≤ j.val * s + i.val) : pre τ n i j = none := by simp [pre, not_lt.mpr h]

lemma pre_pre (τ : Fin s → Fin lam → Option α) {m n : ℕ} (h : n ≤ m) :
    pre (pre τ m) n = pre τ n := by
  funext i j; simp only [pre]; split_ifs with h1 h2 <;> first | rfl | omega

lemma upd_apply (τ : Fin s → Fin lam → Option α) (i : Fin s) (j : Fin lam) (y : α)
    (i' : Fin s) (j' : Fin lam) :
    upd τ i j y i' j' = if i' = i ∧ j' = j then some y else τ i' j' := by
  unfold upd
  by_cases h1 : i' = i
  · subst h1; by_cases h2 : j' = j
    · subst h2; simp
    · simp [h2]
  · simp [h1]

lemma mem_entries {τ : Fin s → Fin lam → Option α} {y : α} :
    y ∈ entries τ ↔ ∃ i j, τ i j = some y := by
  simp [entries, Option.mem_toFinset]

lemma Pupd_pre [NeZero s] [NeZero lam] (A : Finset α) (hA : MM.Feasible A) (o : Fin s → α)
    (τ : Fin s → Fin lam → Option α) {n N : ℕ} (hnN : n < N) (hn : n < s * lam) :
    MM.Pupd f d δ A hA o (pre τ N) n ↔ MM.Pupd f d δ A hA o τ n := by
  unfold Pupd
  rw [pre_pre τ hnN.le, pre_apply_lt (by rw [idx_slot_round hn]; exact hnN)]

/-! ### The invariant (I) -/

lemma inv_entries [NeZero s] [NeZero lam] {A : Finset α} {hA : MM.Feasible A} {o : Fin s → α}
    {τ : Fin s → Fin lam → Option α} {N : ℕ} (hpre : pre τ N = τ)
    (hP : ∀ n < N, MM.Pupd f d δ A hA o τ n) {i : Fin s} {j : Fin lam} {y : α}
    (h : τ i j = some y) :
    (∀ a, o a ≠ y) ∧ MM.Addable A y ∧ ∀ i' j', τ i' j' = some y → i' = i ∧ j' = j := by
  have hlt : ∀ i' j', τ i' j' ≠ none → j'.val * s + i'.val < N := by
    intro i' j' h'
    by_contra hge
    rw [← hpre, pre_apply_ge (not_lt.mp hge)] at h'
    exact h' rfl
  have key : ∀ i' j' y', τ i' j' = some y' → (∀ a, o a ≠ y') ∧ y' ∈ MM.domain A (pre τ (j'.val * s + i'.val)) := by
    intro i' j' y' h'
    obtain ⟨y'', hy'', hO, hD, -⟩ := hP _ (hlt i' j' (by simp [h']))
    obtain ⟨e1, e2⟩ := slot_round_of_idx (lam := lam) i' j'
    rw [e1, e2, h'] at hy''
    cases hy''
    exact ⟨hO, hD⟩
  obtain ⟨hO, hD⟩ := key i j y h
  refine ⟨hO, (mem_filter.mp hD).2.1, fun i' j' h' => ?_⟩
  obtain ⟨-, hD'⟩ := key i' j' y h'
  rcases lt_trichotomy (j.val * s + i.val) (j'.val * s + i'.val) with hc | hc | hc
  · exact absurd (mem_entries.mpr ⟨i, j, by rw [pre_apply_lt hc]; exact h⟩) (mem_filter.mp hD').2.2
  · exact ⟨(idx_inj hc).1.symm, (idx_inj hc).2.symm⟩
  · exact absurd (mem_entries.mpr ⟨i', j', by rw [pre_apply_lt hc]; exact h'⟩) (mem_filter.mp hD).2.2

/-- Lemma 5.2(i): `o_i ∈ D`, and `μ_{i,j}` is a `d`-distribution avoiding `o_i`. -/
lemma shadow_valid [NeZero s] [NeZero lam] {A : Finset α} {hA : MM.Feasible A} {o : Fin s → α}
    (ho_inj : Function.Injective o) (ho_add : ∀ a, MM.Addable A (o a))
    {t : ℕ} (ht : MM.FreqLe' t) (hd : t * (s - 1) ≤ d)
    {τ : Fin s → Fin lam → Option α} {N : ℕ} (hpre : pre τ N = τ)
    (hP : ∀ n < N, MM.Pupd f d δ A hA o τ n) (i : Fin s) :
    o i ∈ MM.domain A τ ∧ (shadowDist A hA o τ i).IsD d ∧ (shadowDist A hA o τ i).Avoids (o i) := by
  have hnotB : ∀ J, o i ∉ shadowMinus o τ i J := by
    intro J h
    obtain ⟨a, ha, he⟩ := mem_image.mp h
    cases hτ : τ a (J a) with
    | none =>
      rw [hτ, Option.getD_none] at he
      exact (mem_erase.mp ha).1 (ho_inj he)
    | some y =>
      rw [hτ, Option.getD_some] at he
      exact (inv_entries MM f d δ hpre hP hτ).1 i he.symm
  refine ⟨?_, fun J => ?_, fun J => ?_⟩
  · refine mem_filter.mpr ⟨mem_univ _, ho_add i, fun h => ?_⟩
    obtain ⟨i', j', h'⟩ := mem_entries.mp h
    exact (inv_entries MM f d δ hpre hP h').1 i rfl
  · simp only [shadowDist]
    split_ifs with h
    · refine (trace_size_le (residual_freqLe A hA s ht) _ _).trans ?_
      refine le_trans (Nat.mul_le_mul_left t ?_) hd
      calc (shadowMinus o τ i J).card ≤ (univ.erase i).card := card_image_le
        _ = s - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    · simp [Profile.empty, Profile.size]
  · simp only [shadowDist]
    split_ifs with h
    · exact (feasible_insert_iff _ (hnotB J)).mp h
    · rintro ⟨a, ha⟩
      have hL := residual_loopless A hA (s := s) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)) a
      simp [Profile.empty, hL] at ha

/-! ### The good branch (Lemma 5.6) -/

theorem branch_exists [NeZero s] [NeZero lam] (rec : Finset α → Finset (Finset α))
    (A : Finset α) (hA : MM.Feasible A) {t : ℕ} (ht : MM.FreqLe' t) (hd : t * (s - 1) ≤ d)
    (hd0 : 0 < d) (hδ : 0 ≤ δ) (o : Fin s → α) (ho_inj : Function.Injective o)
    (ho_add : ∀ a, MM.Addable A (o a)) (Good : Finset α → Prop)
    (hrec : ∀ a, ∃ S ∈ rec (insert (o a) A), Good S) :
    ∀ m ≤ s * lam, ∀ τ : Fin s → Fin lam → Option α, pre τ (s * lam - m) = τ →
      (∀ n < s * lam - m, MM.Pupd f d δ A hA o τ n) →
      (∃ S ∈ MM.fill f d δ rec A m τ, Good S) ∨
      (∃ τf : Fin s → Fin lam → Option α, pre τf (s * lam) = τf ∧
        (∀ n < s * lam, MM.Pupd f d δ A hA o τf n) ∧
        MM.fill f d δ rec A 0 τf ⊆ MM.fill f d δ rec A m τ) := by
  intro m
  induction m with
  | zero =>
    intro _ τ hpre hP
    exact Or.inr ⟨τ, by simpa using hpre, by simpa using hP, subset_refl _⟩
  | succ m ih =>
  intro hm τ hpre hP
  set n := s * lam - (m + 1) with hn_def
  have hn : n < s * lam := by omega
  set i : Fin s := slotOf n
  set j : Fin lam := roundOf s n
  set C := (MM.residual A hA s).rep d δ (MM.domain A τ) (weight f A τ i)
  have hfill : MM.fill f d δ rec A (m + 1) τ =
      C.biUnion fun y => rec (insert y A) ∪ MM.fill f d δ rec A m (upd τ i j y) := by
    simp only [fill, dif_pos hA]; rfl
  obtain ⟨hoD, hIsD, havoid⟩ := shadow_valid MM f d δ ho_inj ho_add ht hd hpre hP i
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
  obtain ⟨y, hyC, hwy, hpy⟩ := (rep_isRep (residual_loopless A hA hs1) hd0 hδ
    (MM.domain A τ) (weight f A τ i)).2 (o i) hoD _ hIsD havoid
  rw [hfill]
  by_cases hyO : ∃ a, o a = y
  · obtain ⟨a, rfl⟩ := hyO
    obtain ⟨S, hS, hG⟩ := hrec a
    exact Or.inl ⟨S, mem_biUnion.mpr ⟨o a, hyC, mem_union_left _ hS⟩, hG⟩
  push Not at hyO
  have hyD : y ∈ MM.domain A τ := rep_subset d δ _ _ hyC
  set τ' := upd τ i j y with hτ'
  have hidx : j.val * s + i.val = n := idx_slot_round hn
  have hagree : ∀ i' j', j'.val * s + i'.val ≠ n → τ' i' j' = τ i' j' := by
    intro i' j' hne
    rw [hτ', upd_apply, if_neg]
    rintro ⟨rfl, rfl⟩; exact hne hidx
  have hpre' : pre τ' (s * lam - m) = τ' := by
    funext i' j'
    simp only [pre]
    split_ifs with h
    · rfl
    · rw [hagree i' j' (by omega), ← hpre, pre_apply_ge (by omega)]
  have hpreN : pre τ' n = τ := by
    funext i' j'
    simp only [pre]
    split_ifs with h
    · rw [hagree i' j' (by omega), ← hpre, pre_apply_lt h]
    · rw [← hpre, pre_apply_ge (not_lt.mp h)]
  have hP' : ∀ n' < s * lam - m, MM.Pupd f d δ A hA o τ' n' := by
    intro n' hn'
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : n' < n + 1)) with h | h
    · have e : pre τ' (n' + 1) = pre τ (n' + 1) := by
        funext i' j'
        simp only [pre]
        split_ifs with h1
        · exact hagree i' j' (by omega)
        · rfl
      rw [← Pupd_pre MM f d δ A hA o τ' (Nat.lt_succ_self n') (by omega), e,
        Pupd_pre MM f d δ A hA o τ (Nat.lt_succ_self n') (by omega)]
      exact hP n' (by omega)
    · subst h
      refine ⟨y, ?_, hyO, ?_, ?_, ?_, ?_⟩
      · rw [hτ', upd_apply, if_pos ⟨rfl, rfl⟩]
      · rw [hpreN]; exact hyD
      · rw [hpreN]; exact hwy
      · rw [hpreN]; exact hpy
      · rw [hpreN]; exact hyC
  rcases ih (by omega) τ' hpre' hP' with ⟨S, hS, hG⟩ | ⟨τf, h1, h2, h3⟩
  · exact Or.inl ⟨S, mem_biUnion.mpr ⟨y, hyC, mem_union_right _ hS⟩, hG⟩
  · refine Or.inr ⟨τf, h1, h2, h3.trans ?_⟩
    intro S hS
    exact mem_biUnion.mpr ⟨y, hyC, mem_union_right _ hS⟩

end Analysis

end Matchoid

end

end MatchoidFPT
