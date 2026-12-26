module

public import MatchoidFPT.Residual

@[expose] public section

namespace MatchoidFPT

/-!
# Candidate sets (Section 4)

* `Matchoid.IsFlatM`: a flat of the matchoid (a flat of one of its matroids, or a set of at
  most one element).
* `Matchoid.IsCand`: Definition 3.2, a `q`-candidate set for `(D, w)`.
* `Matchoid.Fails`, `Matchoid.Kflats`: Observation 3.1 (`K(B)` is a union of at most
  `(t+1)|B|` flats, and `x ∉ K(B)` iff `x` does not fail for `B`).
* `Matchoid.extend_i`, `Matchoid.extend_ii`: Lemma 4.7 (extending feasible sets).
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} [Fintype α] {l : ℕ} (N : Matchoid α l)

/-- A flat of the matchoid: a flat of one of its matroids, or a set of at most one element. -/
def IsFlatM (F : Finset α) : Prop := (∃ a, (N.M a).IsFlat (F : Set α)) ∨ F.card ≤ 1

/-- **Definition 3.2.** `C` is a `q`-candidate set for `(D, w)`: for every `x ∈ D` and every
union `W` of at most `q` flats with `x ∉ W`, some `y ∈ C \ W` has `w(y) ≥ w(x)`. -/
def IsCand (q : ℕ) (D : Finset α) (w : α → ℝ) (C : Finset α) : Prop :=
  C ⊆ D ∧ ∀ x ∈ D, ∀ Fs : Finset (Finset α), Fs.card ≤ q → (∀ F ∈ Fs, N.IsFlatM F) →
    x ∉ Fs.biUnion id → ∃ y ∈ C, y ∉ Fs.biUnion id ∧ w x ≤ w y

/-- `y` fails for `B`: `y ∈ B`, or `B + y` is infeasible. -/
def Fails (B : Finset α) (y : α) : Prop := y ∈ B ∨ ¬ N.Feasible (insert y B)

lemma coe_clF (a : Fin l) (X : Finset α) : (N.clF a X : Set α) = (N.M a).closure X := by
  ext y; simp [clF]

lemma clF_isFlatM (a : Fin l) (X : Finset α) : N.IsFlatM (N.clF a X) :=
  Or.inl ⟨a, by rw [coe_clF]; exact Matroid.isFlat_closure _⟩

lemma singleton_isFlatM (y : α) : N.IsFlatM {y} := Or.inr (by simp)

/-- The flats whose union is `K(B)`: the sets `{b}` for `b ∈ B`, and `cl_a(B ∩ E_a)` for the
`a` with `B ∩ E_a ≠ ∅`. -/
def Kflats (B : Finset α) : Finset (Finset α) :=
  B.image (fun b => {b}) ∪
    (univ.filter fun a => (B.filter (· ∈ (N.M a).E)).Nonempty).image
      fun a => N.clF a (B.filter (· ∈ (N.M a).E))

variable {N}

lemma Kflats_flat {B : Finset α} {F : Finset α} (hF : F ∈ N.Kflats B) : N.IsFlatM F := by
  rcases mem_union.mp hF with h | h
  · obtain ⟨b, -, rfl⟩ := mem_image.mp h; exact N.singleton_isFlatM b
  · obtain ⟨a, -, rfl⟩ := mem_image.mp h; exact N.clF_isFlatM a _

lemma Kflats_card {t : ℕ} (ht : N.FreqLe' t) (B : Finset α) :
    (N.Kflats B).card ≤ (t + 1) * B.card := by
  refine (card_union_le _ _).trans ?_
  have h1 : (B.image fun b => ({b} : Finset α)).card ≤ B.card := card_image_le
  have h2 : (univ.filter fun a => (B.filter (· ∈ (N.M a).E)).Nonempty).card ≤ t * B.card := by
    have hsub : (univ.filter fun a => (B.filter (· ∈ (N.M a).E)).Nonempty) ⊆
        B.biUnion fun b => univ.filter fun a => b ∈ (N.M a).E := by
      intro a ha
      obtain ⟨b, hb⟩ := (mem_filter.mp ha).2
      obtain ⟨hbB, hbE⟩ := mem_filter.mp hb
      exact mem_biUnion.mpr ⟨b, hbB, mem_filter.mpr ⟨mem_univ _, hbE⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ b ∈ B, (univ.filter fun a => b ∈ (N.M a).E).card ≤ ∑ _b ∈ B, t :=
          sum_le_sum fun b _ => ht b
      _ = t * B.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have h3 := card_image_le (s := univ.filter fun a => (B.filter (· ∈ (N.M a).E)).Nonempty)
    (f := fun a => N.clF a (B.filter (· ∈ (N.M a).E)))
  rw [add_mul, one_mul]
  omega

/-- **Observation 3.1.** For a loopless matchoid and a feasible `B`, `x ∉ K(B)` iff `x` does
not fail for `B`. -/
lemma not_mem_K_iff (hL : N.Loopless) {B : Finset α} (hB : N.Feasible B) (x : α) :
    x ∉ (N.Kflats B).biUnion id ↔ ¬ N.Fails B x := by
  unfold Fails
  push Not
  constructor
  · intro h
    have hxB : x ∉ B := fun hx => h (mem_biUnion.mpr ⟨{x}, mem_union_left _
      (mem_image.mpr ⟨x, hx, rfl⟩), by simp⟩)
    refine ⟨hxB, (feasible_insert_iff hB hxB).mpr ?_⟩
    rintro ⟨a, ha⟩
    apply h
    have hZ : (((trace B hB).Z a : Finset α) : Set α) = ((B.filter (· ∈ (N.M a).E) : Finset α) :
        Set α) := by rw [coe_trace_Z]; ext y; simp
    rw [hZ] at ha
    have hne : (B.filter (· ∈ (N.M a).E)).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h0
      rw [h0, coe_empty, hL a] at ha
      exact ha
    refine mem_biUnion.mpr ⟨N.clF a (B.filter (· ∈ (N.M a).E)), mem_union_right _
      (mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hne⟩, rfl⟩), ?_⟩
    simp only [id, clF, mem_filter, mem_univ, true_and]
    exact ha
  · rintro ⟨hxB, hfeas⟩ h
    obtain ⟨F, hF, hxF⟩ := mem_biUnion.mp h
    rcases mem_union.mp hF with h' | h'
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp h'
      simp only [id, mem_singleton] at hxF
      exact hxB (hxF ▸ hb)
    · obtain ⟨a, -, rfl⟩ := mem_image.mp h'
      apply (feasible_insert_iff hB hxB).mp hfeas
      refine ⟨a, ?_⟩
      have hZ : (((trace B hB).Z a : Finset α) : Set α) = ((B.filter (· ∈ (N.M a).E) :
          Finset α) : Set α) := by rw [coe_trace_Z]; ext y; simp
      rw [hZ]
      simpa [id, clF] using hxF

/-- **Lemma 4.7(i).** If `q ≥ (t+1)kν + h`, then for every `x ∈ D` and `X` with `x ∉ X`,
`|X| ≤ h`, and feasible sets `B₁, …, B_ν` of size at most `k` for which `x` does not fail,
some `y ∈ C \ X` with `w(y) ≥ w(x)` fails for none of them. -/
theorem extend_i (hL : N.Loopless) {t : ℕ} (ht : N.FreqLe' t) {k q ν h : ℕ}
    (hq : (t + 1) * k * ν + h ≤ q) {D C : Finset α} {w : α → ℝ} (hC : N.IsCand q D w C)
    {x : α} (hx : x ∈ D) {X : Finset α} (hxX : x ∉ X) (hX : X.card ≤ h)
    (Bs : Fin ν → Finset α) (hB : ∀ j, N.Feasible (Bs j) ∧ (Bs j).card ≤ k ∧ ¬ N.Fails (Bs j) x) :
    ∃ y ∈ C, y ∉ X ∧ w x ≤ w y ∧ ∀ j, ¬ N.Fails (Bs j) y := by
  set Fs := ((univ : Finset (Fin ν)).biUnion fun j => N.Kflats (Bs j)) ∪ X.image fun z => {z}
  have hcard : Fs.card ≤ q := by
    refine (card_union_le _ _).trans ?_
    have h1 : ((univ : Finset (Fin ν)).biUnion fun j => N.Kflats (Bs j)).card ≤
        (t + 1) * k * ν := by
      refine card_biUnion_le.trans ?_
      calc ∑ j : Fin ν, (N.Kflats (Bs j)).card ≤ ∑ _j : Fin ν, (t + 1) * k :=
            sum_le_sum fun j _ => (Kflats_card ht _).trans (Nat.mul_le_mul_left _ (hB j).2.1)
        _ = (t + 1) * k * ν := by simp [mul_comm]
    have h2 : (X.image fun z => ({z} : Finset α)).card ≤ h := card_image_le.trans hX
    omega
  have hflat : ∀ F ∈ Fs, N.IsFlatM F := by
    intro F hF
    rcases mem_union.mp hF with h' | h'
    · obtain ⟨j, -, hj⟩ := mem_biUnion.mp h'; exact Kflats_flat hj
    · obtain ⟨z, -, rfl⟩ := mem_image.mp h'; exact N.singleton_isFlatM z
  have hmem : ∀ z, z ∈ Fs.biUnion id ↔ (∃ j, z ∈ (N.Kflats (Bs j)).biUnion id) ∨ z ∈ X := by
    intro z
    simp only [Fs, mem_biUnion, mem_union, mem_univ, true_and, mem_image, id]
    constructor
    · rintro ⟨F, (⟨j, hj⟩ | ⟨z', hz', rfl⟩), hz⟩
      · exact Or.inl ⟨j, F, hj, hz⟩
      · rw [mem_singleton] at hz; subst hz; exact Or.inr hz'
    · rintro (⟨j, F, hj, hz⟩ | hz)
      · exact ⟨F, Or.inl ⟨j, hj⟩, hz⟩
      · exact ⟨{z}, Or.inr ⟨z, hz, rfl⟩, mem_singleton_self _⟩
  have hxW : x ∉ Fs.biUnion id := by
    rw [hmem]
    rintro (⟨j, hj⟩ | hj)
    · exact (not_mem_K_iff hL (hB j).1 x).mpr (hB j).2.2 hj
    · exact hxX hj
  obtain ⟨y, hyC, hyW, hwy⟩ := hC.2 x hx Fs hcard hflat hxW
  rw [hmem, not_or] at hyW
  push Not at hyW
  exact ⟨y, hyC, hyW.2, hwy, fun j => (not_mem_K_iff hL (hB j).1 y).mp (hyW.1 j)⟩

/-- **Lemma 4.7(ii).** If moreover `|C| (1 - δ)^ν < 1`, then for a random feasible set `B`
(uniform over a finite nonempty `Ω`) of size at most `k` for which `x` never fails, some
`y ∈ C \ X` with `w(y) ≥ w(x)` fails for `B` with probability at most `δ`. -/
theorem extend_ii (hL : N.Loopless) {t : ℕ} (ht : N.FreqLe' t) {k q ν h : ℕ}
    (hq : (t + 1) * k * ν + h ≤ q) {D C : Finset α} {w : α → ℝ} (hC : N.IsCand q D w C)
    {x : α} (hx : x ∈ D) {X : Finset α} (hxX : x ∉ X) (hX : X.card ≤ h)
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (B : Ω → Finset α)
    (hB : ∀ ω, N.Feasible (B ω) ∧ (B ω).card ≤ k ∧ ¬ N.Fails (B ω) x)
    {δ : ℝ} (hδ1 : δ ≤ 1) (hQ : (C.card : ℝ) * (1 - δ) ^ ν < 1) :
    ∃ y ∈ C, y ∉ X ∧ w x ≤ w y ∧
      ((univ.filter fun ω => N.Fails (B ω) y).card : ℝ) ≤ δ * Fintype.card Ω := by
  by_contra hcon
  push Not at hcon
  set C' := C.filter fun y => y ∉ X ∧ w x ≤ w y
  have hbad : ∀ y ∈ C', δ * Fintype.card Ω < (univ.filter fun ω => N.Fails (B ω) y).card := by
    intro y hy
    have h' := mem_filter.mp hy
    exact hcon y h'.1 h'.2.1 h'.2.2
  have h1δ : 0 ≤ 1 - δ := by linarith
  -- `ν` outcomes that leave few survivors
  have build : ∀ m : ℕ, ∃ Bs : Fin m → Finset α, (∀ j, ∃ ω, Bs j = B ω) ∧
      ((C'.filter fun y => ∀ j, ¬ N.Fails (Bs j) y).card : ℝ) ≤ (1 - δ) ^ m * C'.card := by
    intro m
    induction m with
    | zero => exact ⟨Fin.elim0, fun j => j.elim0, by simpa using card_filter_le C' _⟩
    | succ m ih =>
      obtain ⟨Bs, hBs, hsurv⟩ := ih
      set Z := C'.filter fun y => ∀ j, ¬ N.Fails (Bs j) y
      -- an outcome that kills a `δ` fraction of `Z`
      have hω : ∃ ω, ((Z.filter fun y => ¬ N.Fails (B ω) y).card : ℝ) ≤ (1 - δ) * Z.card := by
        by_contra hno
        push Not at hno
        rcases Z.eq_empty_or_nonempty with hZ | hZ
        · obtain ⟨ω⟩ := ‹Nonempty Ω›
          have := hno ω
          rw [hZ] at this; simp at this
        have hsum : ∑ ω, ((Z.filter fun y => N.Fails (B ω) y).card : ℝ) =
            ∑ y ∈ Z, ((univ.filter fun ω => N.Fails (B ω) y).card : ℝ) := by
          simp only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter]
          exact sum_comm
        have hlt1 : ∑ ω, ((Z.filter fun y => N.Fails (B ω) y).card : ℝ) <
            ∑ _ω : Ω, δ * Z.card := by
          refine sum_lt_sum_of_nonempty univ_nonempty fun ω _ => ?_
          have e := card_filter_add_card_filter_not (s := Z) (fun y => N.Fails (B ω) y)
          have hne := hno ω
          have : ((Z.filter fun y => N.Fails (B ω) y).card : ℝ) +
              (Z.filter fun y => ¬ N.Fails (B ω) y).card = Z.card := by exact_mod_cast e
          linarith
        have hge : ∑ y ∈ Z, δ * Fintype.card Ω ≤
            ∑ y ∈ Z, ((univ.filter fun ω => N.Fails (B ω) y).card : ℝ) :=
          sum_le_sum fun y hy => (hbad y (mem_filter.mp hy).1).le
        rw [← hsum] at hge
        simp only [sum_const, nsmul_eq_mul, card_univ] at hlt1 hge
        nlinarith
      obtain ⟨ω, hωZ⟩ := hω
      refine ⟨(Fin.cons (B ω) Bs : Fin (m + 1) → Finset α), ?_, ?_⟩
      · intro j
        refine Fin.cases ⟨ω, rfl⟩ (fun j' => ?_) j
        simpa using hBs j'
      · have e : (C'.filter fun y => ∀ j : Fin (m + 1),
            ¬ N.Fails ((Fin.cons (B ω) Bs : Fin (m + 1) → Finset α) j) y)
            = Z.filter fun y => ¬ N.Fails (B ω) y := by
          ext y
          simp only [Z, mem_filter, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
          tauto
        rw [e, pow_succ]
        calc ((Z.filter fun y => ¬ N.Fails (B ω) y).card : ℝ) ≤ (1 - δ) * Z.card := hωZ
          _ ≤ (1 - δ) * ((1 - δ) ^ m * C'.card) := mul_le_mul_of_nonneg_left hsurv h1δ
          _ = (1 - δ) ^ m * (1 - δ) * C'.card := by ring
  obtain ⟨Bs, hBs, hsurv⟩ := build ν
  have hC'C : (C'.card : ℝ) ≤ C.card := by exact_mod_cast card_filter_le C _
  have hlt : ((C'.filter fun y => ∀ j, ¬ N.Fails (Bs j) y).card : ℝ) < 1 := by
    calc _ ≤ (1 - δ) ^ ν * C'.card := hsurv
      _ ≤ (1 - δ) ^ ν * C.card := mul_le_mul_of_nonneg_left hC'C (pow_nonneg h1δ _)
      _ < 1 := by rw [mul_comm]; exact hQ
  have hempty : (C'.filter fun y => ∀ j, ¬ N.Fails (Bs j) y) = ∅ := by
    rw [← card_eq_zero]
    have : (C'.filter fun y => ∀ j, ¬ N.Fails (Bs j) y).card < 1 := by exact_mod_cast hlt
    omega
  have hBs' : ∀ j, N.Feasible (Bs j) ∧ (Bs j).card ≤ k ∧ ¬ N.Fails (Bs j) x := by
    intro j; obtain ⟨ω, hω⟩ := hBs j; rw [hω]; exact hB ω
  obtain ⟨y, hyC, hyX, hwy, hyok⟩ := extend_i hL ht hq hC hx hxX hX Bs hBs'
  have : y ∈ (C'.filter fun y => ∀ j, ¬ N.Fails (Bs j) y) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hyC, hyX, hwy⟩, hyok⟩
  rw [hempty] at this
  exact absurd this (notMem_empty _)

end Matchoid

end

end MatchoidFPT
