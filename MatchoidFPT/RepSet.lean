module

public import MatchoidFPT.Matchoid
public import MatchoidFPT.MatroidFacts

@[expose] public section

namespace MatchoidFPT

/-!
# Approximate representative sets (Section 3 of the paper)

Definitions: profiles (Def 2.1), finitely supported distributions over profiles,
`(d,δ)`-representative sets (Def 2.4), the procedure `OnlineRep` (Alg 1), caps and
chained sets (Def 3.2).

Main results:
* `Matchoid.rep_isRep` : Lemma 3.1, the output of `OnlineRep` is `(d,δ)`-representative.
* `Matchoid.chained_card_le` : Lemma 3.3, the chain lemma.
* `Matchoid.rep_card_le` : the size bound `|C| ≤ (d/δ+1)^(tκ)`.
* `Matchoid.exists_small_rep` : the combinatorial content of Theorem 1.1.
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} {l : ℕ} (MM : Matchoid α l)

/-- Definition 2.1. A profile is one independent set `Z a` of every matroid. -/
structure Profile where
  Z : Fin l → Finset α
  indep : ∀ a, (MM.M a).Indep (Z a)

namespace Profile

variable {MM}

/-- The size `∑_a |Z_a|` of a profile. -/
def size (P : Profile MM) : ℕ := ∑ a, (P.Z a).card

/-- `P` blocks `x` if `x ∈ cl_a(Z_a)` for some `a` (closures in Mathlib lie in `E_a`,
so this is the same as asking `a ∈ L(x)`). -/
def Blocks (P : Profile MM) (x : α) : Prop := ∃ a, x ∈ (MM.M a).closure (P.Z a)

/-- A one-component profile: at most one component is nonempty. -/
def OneComp (P : Profile MM) : Prop := ∀ a b, P.Z a ≠ ∅ → P.Z b ≠ ∅ → a = b

/-- `P` respects the cap `(B, β)`: `|Z_a| ≤ β a` for `a ∈ B` (Def 3.2). -/
def Respects (P : Profile MM) (B : Finset (Fin l)) (β : Fin l → ℕ) : Prop :=
  ∀ a ∈ B, (P.Z a).card ≤ β a

/-- The empty profile. -/
def empty : Profile MM := ⟨fun _ => ∅, fun a => by simpa using (MM.M a).empty_indep⟩

open Classical in
/-- The one-component profile keeping only the component `b` of `P`. -/
noncomputable def single (P : Profile MM) (b : Fin l) : Profile MM :=
  ⟨fun a => if a = b then P.Z b else ∅, fun a => by
    by_cases h : a = b
    · subst h; simpa using P.indep a
    · simpa [h] using (MM.M a).empty_indep⟩

end Profile

/-- A finitely supported probability distribution over profiles, given by a finite
index type, nonnegative weights summing to one, and a profile for every index. -/
structure Dist where
  ι : Type
  [fin : Fintype ι]
  p : ι → ℝ
  nonneg : ∀ i, 0 ≤ p i
  sum_one : ∑ i, p i = 1
  Z : ι → Profile MM

attribute [instance] Dist.fin

namespace Dist

variable {MM}

open Classical in
/-- `μ[x]`, the probability that a profile drawn from `μ` blocks `x`. -/
noncomputable def prob (μ : Dist MM) (x : α) : ℝ :=
  ∑ i, if (μ.Z i).Blocks x then μ.p i else 0

/-- `μ` avoids `x`: no profile of `μ` blocks `x`. -/
def Avoids (μ : Dist MM) (x : α) : Prop := ∀ i, ¬ (μ.Z i).Blocks x

/-- `μ` is a `d`-distribution: every profile has size at most `d`. -/
def IsD (μ : Dist MM) (d : ℕ) : Prop := ∀ i, (μ.Z i).size ≤ d

lemma prob_nonneg (μ : Dist MM) (x : α) : 0 ≤ μ.prob x := by
  classical
  unfold prob
  exact sum_nonneg fun i _ => by split_ifs <;> simp [μ.nonneg i]

lemma prob_eq_zero_of_avoids {μ : Dist MM} {x : α} (h : μ.Avoids x) : μ.prob x = 0 := by
  classical
  unfold prob
  exact sum_eq_zero fun i _ => by simp [h i]

end Dist

/-- Definition 2.4. `C` is `(d,δ)`-representative for `(D,w)`. -/
def IsRep (d : ℕ) (δ : ℝ) (D : Finset α) (w : α → ℝ) (C : Finset α) : Prop :=
  C ⊆ D ∧ ∀ o ∈ D, ∀ μ : Dist MM, μ.IsD d → μ.Avoids o →
    ∃ y ∈ C, w o ≤ w y ∧ μ.prob y ≤ δ

/-- Every matroid is loopless (`cl_a(∅) = ∅`). -/
def Loopless : Prop := ∀ a, (MM.M a).closure ∅ = ∅

/-- Every matroid has rank at most `k`. -/
def RankLe (k : ℕ) : Prop := ∀ a, (MM.M a).eRank ≤ k

variable {MM}

lemma Profile.not_mem_closure_empty (hL : MM.Loopless) (a : Fin l) (x : α) :
    x ∉ (MM.M a).closure ((∅ : Finset α) : Set α) := by
  simp [hL a]

lemma Profile.ne_empty_of_mem_closure (hL : MM.Loopless) {P : Profile MM} {a : Fin l} {x : α}
    (h : x ∈ (MM.M a).closure (P.Z a)) : P.Z a ≠ ∅ := by
  rintro h'
  rw [h'] at h
  exact Profile.not_mem_closure_empty hL a x h

lemma Profile.blocks_of_single_blocks (hL : MM.Loopless) {P : Profile MM} {b : Fin l} {x : α}
    (h : (P.single b).Blocks x) : P.Blocks x := by
  classical
  obtain ⟨a, ha⟩ := h
  by_cases hab : a = b
  · subst hab; exact ⟨a, by simpa [Profile.single] using ha⟩
  · simp [Profile.single, hab] at ha
    exact absurd ha (by simpa using Profile.not_mem_closure_empty hL a x)

lemma Profile.card_nonempty_le_size (P : Profile MM) :
    (univ.filter fun a => P.Z a ≠ ∅).card ≤ P.size := by
  classical
  unfold Profile.size
  rw [card_eq_sum_ones]
  calc ∑ a ∈ univ.filter (fun a => P.Z a ≠ ∅), 1
      ≤ ∑ a ∈ univ.filter (fun a => P.Z a ≠ ∅), (P.Z a).card := by
        refine sum_le_sum fun a ha => ?_
        simp only [mem_filter] at ha
        exact Finset.card_pos.mpr (ne_empty_iff_nonempty.mp ha.2)
    _ ≤ ∑ a, (P.Z a).card := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => Nat.zero_le _)

lemma Profile.card_le_size (P : Profile MM) (a : Fin l) : (P.Z a).card ≤ P.size := by
  unfold Profile.size
  exact single_le_sum (f := fun a => (P.Z a).card) (fun _ _ => Nat.zero_le _) (mem_univ a)

lemma Profile.card_le_rank {k : ℕ} (hk : MM.RankLe k) (P : Profile MM) (a : Fin l) :
    (P.Z a).card ≤ k := by
  have h := (P.indep a).encard_le_eRank
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h.trans (hk a)

/-! ### The one-component reduction (used in Lemma 3.1) -/

open Classical in
/-- From a `d`-distribution `μ`, draw `𝒵 ∼ μ`, pick a uniformly random nonempty component,
and empty the others. -/
noncomputable def Dist.oneComp (μ : Dist MM) : Dist MM where
  ι := μ.ι × Option (Fin l)
  p := fun ia => match ia with
    | (i, none) => if (univ.filter fun a => (μ.Z i).Z a ≠ ∅) = ∅ then μ.p i else 0
    | (i, some a) => if (μ.Z i).Z a ≠ ∅ then
        μ.p i / (univ.filter fun a => (μ.Z i).Z a ≠ ∅).card else 0
  nonneg := by
    rintro ⟨i, _ | a⟩
    · dsimp only; split_ifs <;> simp [μ.nonneg i]
    · dsimp only; split_ifs
      · exact div_nonneg (μ.nonneg i) (Nat.cast_nonneg _)
      · exact le_refl 0
  sum_one := by
    rw [Fintype.sum_prod_type, ← μ.sum_one]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_option]
    dsimp only
    set N := univ.filter fun a => (μ.Z i).Z a ≠ ∅
    have hs : (∑ a, if (μ.Z i).Z a ≠ ∅ then μ.p i / (N.card : ℝ) else 0)
        = ∑ a ∈ N, μ.p i / (N.card : ℝ) := by
      rw [sum_filter]
    rw [hs, sum_const, nsmul_eq_mul]
    by_cases hN : N = ∅
    · simp [hN]
    · have : (N.card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr (ne_empty_iff_nonempty.mp hN)).ne'
      rw [ite_eq_right_iff.mpr (fun h => absurd h hN), mul_div_cancel₀ _ this, zero_add]
  Z := fun ia => match ia with
    | (_, none) => Profile.empty
    | (i, some a) => (μ.Z i).single a

lemma Dist.oneComp_spec (hL : MM.Loopless) {d : ℕ} (μ : Dist MM) (hd : μ.IsD d) :
    (∀ j, (μ.oneComp.Z j).OneComp ∧ (μ.oneComp.Z j).size ≤ d) ∧
    (∀ x, μ.Avoids x → μ.oneComp.Avoids x) ∧
    (∀ x, μ.prob x ≤ d * μ.oneComp.prob x) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, _ | b⟩
    · refine ⟨fun a b ha _ => (ha (by simp [Dist.oneComp, Profile.empty])).elim, ?_⟩
      simp [Dist.oneComp, Profile.empty, Profile.size]
    · refine ⟨fun a a' ha ha' => ?_, ?_⟩
      · by_cases h1 : a = b
        · by_cases h2 : a' = b
          · rw [h1, h2]
          · exact absurd (by simp [Dist.oneComp, Profile.single, h2]) ha'
        · exact absurd (by simp [Dist.oneComp, Profile.single, h1]) ha
      refine le_trans ?_ (hd i)
      simp only [Dist.oneComp, Profile.single, Profile.size]
      calc (∑ a, (if a = b then (μ.Z i).Z b else ∅).card)
          = ((μ.Z i).Z b).card := by
            rw [sum_eq_single b (fun a _ hab => by simp [hab]) (by simp)]; simp
        _ ≤ (μ.Z i).size := Profile.card_le_size _ b
  · rintro x hx ⟨i, _ | b⟩ hb
    · obtain ⟨a, ha⟩ := hb
      exact Profile.not_mem_closure_empty hL a x (by simpa [Dist.oneComp, Profile.empty] using ha)
    · exact hx i (Profile.blocks_of_single_blocks hL hb)
  · intro x
    unfold Dist.prob
    change _ ≤ (d : ℝ) * ∑ j : μ.ι × Option (Fin l),
      (if (μ.oneComp.Z j).Blocks x then μ.oneComp.p j else 0)
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [Fintype.sum_option]
    set N := univ.filter fun a => (μ.Z i).Z a ≠ ∅
    have hterm : ∀ j : μ.oneComp.ι, 0 ≤ (if (μ.oneComp.Z j).Blocks x then μ.oneComp.p j else 0) :=
      fun j => by split_ifs <;> simp [μ.oneComp.nonneg j]
    have h0 := hterm (i, none)
    have h1 := sum_nonneg fun a (_ : a ∈ univ) => hterm (i, some a)
    have hdnn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    by_cases hb : (μ.Z i).Blocks x
    · rw [if_pos hb]
      obtain ⟨a0, ha0⟩ := hb
      have ha0N : a0 ∈ N := by
        simp only [N, mem_filter, mem_univ, true_and]
        exact Profile.ne_empty_of_mem_closure hL ha0
      have hNpos : (0 : ℝ) < N.card := by exact_mod_cast Finset.card_pos.mpr ⟨a0, ha0N⟩
      have hNd : (N.card : ℝ) ≤ d := by
        exact_mod_cast (Profile.card_nonempty_le_size _).trans (hd i)
      have hblk : ((μ.Z i).single a0).Blocks x := ⟨a0, by simpa [Profile.single] using ha0⟩
      have hone : μ.p i / N.card ≤ ∑ a, (if (μ.oneComp.Z (i, some a)).Blocks x
          then μ.oneComp.p (i, some a) else 0) := by
        have := single_le_sum (f := fun a => if (μ.oneComp.Z (i, some a)).Blocks x
          then μ.oneComp.p (i, some a) else 0) (fun a _ => hterm (i, some a)) (mem_univ a0)
        refine le_trans (le_of_eq ?_) this
        have h1 : (μ.oneComp.Z (i, some a0)).Blocks x := hblk
        have h2 : (μ.Z i).Z a0 ≠ ∅ := by simpa [N] using ha0N
        simp only [h1, if_true]
        simp [Dist.oneComp, h2, N]
      have hmain : μ.p i ≤ d * (μ.p i / N.card) := by
        rw [mul_div_assoc', le_div_iff₀ hNpos]
        nlinarith [μ.nonneg i]
      calc μ.p i ≤ d * (μ.p i / N.card) := hmain
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hdnn
    · rw [if_neg hb]
      exact mul_nonneg hdnn (add_nonneg h0 h1)

/-! ### Restriction of one component to a flat (Lemma 2.3) -/

/-- Lemma 2.3: replace `Z_b` by a maximal independent subset of `cl_b(Z_b) ∩ cl_b(J)`. -/
def Profile.restrictAt (P : Profile MM) (b : Fin l) (J : Set α) : Profile MM :=
  ⟨Function.update P.Z b ((MM.M b).exists_indep_closure_eq_inter (P.indep b) J).choose,
    fun a => by
      by_cases h : a = b
      · subst h
        simpa using ((MM.M a).exists_indep_closure_eq_inter (P.indep a) J).choose_spec.1
      · simpa [Function.update_of_ne h] using P.indep a⟩

section restrict

variable (P : Profile MM) (b : Fin l) (J : Set α)

lemma Profile.restrictAt_spec :
    (MM.M b).Indep ((P.restrictAt b J).Z b) ∧
    (MM.M b).closure ((P.restrictAt b J).Z b) = (MM.M b).closure (P.Z b) ∩ (MM.M b).closure J ∧
    (((P.restrictAt b J).Z b : Finset α) : Set α) ⊆ (MM.M b).closure (P.Z b) ∧
    ((P.restrictAt b J).Z b).card ≤ (P.Z b).card := by
  simpa [Profile.restrictAt] using
    ((MM.M b).exists_indep_closure_eq_inter (P.indep b) J).choose_spec

lemma Profile.restrictAt_ne {a : Fin l} (h : a ≠ b) : (P.restrictAt b J).Z a = P.Z a := by
  simp [Profile.restrictAt, Function.update_of_ne h]

variable {P b J}

lemma Profile.restrictAt_closure_subset (a : Fin l) :
    (MM.M a).closure ((P.restrictAt b J).Z a) ⊆ (MM.M a).closure (P.Z a) := by
  by_cases h : a = b
  · subst h; rw [(P.restrictAt_spec a J).2.1]; exact Set.inter_subset_left
  · rw [P.restrictAt_ne b J h]

lemma Profile.blocks_of_restrictAt {x : α} (h : (P.restrictAt b J).Blocks x) : P.Blocks x := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, Profile.restrictAt_closure_subset a ha⟩

lemma Profile.restrictAt_blocks {x : α} (hx : x ∈ (MM.M b).closure J) (h : P.Blocks x) :
    (P.restrictAt b J).Blocks x := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  by_cases hab : a = b
  · subst hab; rw [(P.restrictAt_spec a J).2.1]; exact ⟨ha, hx⟩
  · rwa [P.restrictAt_ne b J hab]

lemma Profile.restrictAt_size_le : (P.restrictAt b J).size ≤ P.size := by
  unfold Profile.size
  refine sum_le_sum fun a _ => ?_
  by_cases hab : a = b
  · subst hab; exact (P.restrictAt_spec a J).2.2.2
  · rw [P.restrictAt_ne b J hab]

lemma Profile.restrictAt_ne_empty (hL : MM.Loopless) {a : Fin l}
    (h : (P.restrictAt b J).Z a ≠ ∅) : P.Z a ≠ ∅ := by
  intro h0
  apply h
  by_cases hab : a = b
  · subst hab
    obtain ⟨hI, -, hIZ, -⟩ := P.restrictAt_spec a J
    rw [h0] at hIZ
    simp only [coe_empty, hL a] at hIZ
    exact Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hIZ)
  · rw [P.restrictAt_ne b J hab, h0]

lemma Profile.restrictAt_oneComp (hL : MM.Loopless) (h : P.OneComp) :
    (P.restrictAt b J).OneComp := fun a a' ha ha' =>
  h a a' (Profile.restrictAt_ne_empty hL ha) (Profile.restrictAt_ne_empty hL ha')

end restrict

/-- The distribution obtained by applying `restrictAt` to every profile. -/
def Dist.restrictAt (μ : Dist MM) (b : Fin l) (J : Set α) : Dist MM :=
  { μ with Z := fun i => (μ.Z i).restrictAt b J }

lemma Dist.prob_le_restrictAt (μ : Dist MM) (b : Fin l) (J : Set α) {x : α}
    (hx : x ∈ (MM.M b).closure J) : μ.prob x ≤ (μ.restrictAt b J).prob x := by
  unfold Dist.prob Dist.restrictAt
  refine sum_le_sum fun i _ => ?_
  dsimp only
  by_cases h : (μ.Z i).Blocks x
  · rw [if_pos h, if_pos (Profile.restrictAt_blocks hx h)]
  · rw [if_neg h]; split_ifs <;> simp [μ.nonneg i]

/-! ### Caps, witnesses, and chained sets (Definition 3.2) -/

variable (MM) in
/-- `μ` witnesses the pair `(C, x)` under the cap `(B, β)`: a `d`-distribution over
one-component profiles respecting the cap, avoiding `x`, and blocking every element of
`C` with probability more than `δ / d`. -/
def Witness (d : ℕ) (δ : ℝ) (B : Finset (Fin l)) (β : Fin l → ℕ) (C : Finset α) (x : α)
    (μ : Dist MM) : Prop :=
  (∀ i, (μ.Z i).OneComp ∧ (μ.Z i).size ≤ d ∧ (μ.Z i).Respects B β ∧ ¬ (μ.Z i).Blocks x) ∧
  ∀ c ∈ C, δ / d < μ.prob c

variable (MM) in
/-- Definition 3.2(3), as an inductive predicate: `insert x T` is chained if `T` is
chained, `x ∈ E_a` for `a ∈ B`, and some witness exists for `(T, x)`. -/
inductive Chained (d : ℕ) (δ : ℝ) (B : Finset (Fin l)) (β : Fin l → ℕ) : Finset α → Prop
  | nil : Chained d δ B β ∅
  | cons {T : Finset α} {x : α} : Chained d δ B β T → x ∉ T → (∀ a ∈ B, x ∈ (MM.M a).E) →
      (∃ μ, MM.Witness d δ B β T x μ) → Chained d δ B β (insert x T)

lemma Chained.mem_E {d : ℕ} {δ : ℝ} {B : Finset (Fin l)} {β : Fin l → ℕ} {T : Finset α}
    (h : MM.Chained d δ B β T) : ∀ c ∈ T, ∀ a ∈ B, c ∈ (MM.M a).E := by
  induction h with
  | nil => simp
  | cons _ _ hxE _ ih =>
    intro c hc
    rcases mem_insert.mp hc with rfl | hc
    · exact hxE
    · exact ih c hc

/-- The restriction step in the proof of Lemma 3.3: the elements of a chained set that
lie in the flat `cl_b(J)` are chained under the new cap. -/
lemma Chained.restrict (hL : MM.Loopless) {d : ℕ} {δ : ℝ} {B : Finset (Fin l)}
    {β : Fin l → ℕ} {T : Finset α} (h : MM.Chained d δ B β T) (b : Fin l) (J : Finset α)
    (hJ : (MM.M b).Indep J) :
    MM.Chained d δ (insert b B) (Function.update β b (J.card - 1))
      (T.filter (· ∈ (MM.M b).closure J)) := by
  induction h with
  | nil => simpa using Chained.nil
  | @cons T x _ hxT hxE hμ ih =>
    rw [filter_insert]
    split_ifs with hx
    · refine Chained.cons ih (by simp [hxT]) ?_ ?_
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact (MM.M a).closure_subset_ground _ hx
        · exact hxE a ha
      · obtain ⟨μ, hμ1, hμ2⟩ := hμ
        refine ⟨μ.restrictAt b J, fun i => ?_, fun c hc => ?_⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hμ1 i
          refine ⟨Profile.restrictAt_oneComp hL h1, (Profile.restrictAt_size_le).trans h2,
            fun a ha => ?_, fun hb => h4 (Profile.blocks_of_restrictAt hb)⟩
          by_cases hab : a = b
          · subst hab
            obtain ⟨hI, hcl, -, -⟩ := (μ.Z i).restrictAt_spec a J
            simp only [Function.update_self]
            have hIJ : (((μ.Z i).restrictAt a J).Z a : Set α) ⊆ (MM.M a).closure J := by
              refine ((MM.M a).subset_closure _ hI.subset_ground).trans ?_
              rw [hcl]; exact Set.inter_subset_right
            have hxI : x ∉ (MM.M a).closure (((μ.Z i).restrictAt a J).Z a) := by
              rw [hcl]; exact fun hx' => h4 ⟨a, hx'.1⟩
            have := (MM.M a).card_lt_of_closure_ssubset hI hJ hIJ hx hxI
            show (((μ.Z i).restrictAt a J).Z a).card ≤ _
            omega
          · show (((μ.Z i).restrictAt b J).Z a).card ≤ _
            rw [Function.update_of_ne hab, (μ.Z i).restrictAt_ne b J hab]
            exact h3 a ((mem_insert.mp ha).resolve_left hab)
        · simp only [mem_filter] at hc
          refine lt_of_lt_of_le (hμ2 c hc.1) ?_
          exact μ.prob_le_restrictAt b J hc.2
    · exact ih

/-! ### The chain lemma (Lemma 3.3) -/

/-- The potential `Φ(B, β) = ∑_{a ∈ B} β(a) + κ (t - |B|)` of a cap. -/
def potential (κ t : ℕ) (B : Finset (Fin l)) (β : Fin l → ℕ) : ℕ :=
  ∑ a ∈ B, β a + κ * (t - B.card)

/-- `q(p) = ∑_{i ≤ p} r^i`, defined by `q(0) = 1`, `q(p+1) = 1 + r q(p)`. -/
def qseq (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | p + 1 => 1 + r * qseq r p

lemma one_le_qseq {r : ℝ} (hr : 0 ≤ r) : ∀ p, 1 ≤ qseq r p
  | 0 => le_refl _
  | p + 1 => by
    have := one_le_qseq hr p
    simp only [qseq]; nlinarith

lemma qseq_le_pow {r : ℝ} (hr : 0 ≤ r) : ∀ p, qseq r p ≤ (r + 1) ^ p
  | 0 => by simp [qseq]
  | p + 1 => by
    have h := qseq_le_pow hr p
    have h1 : 1 ≤ (r + 1) ^ p := one_le_pow₀ (by linarith)
    simp only [qseq, pow_succ]
    nlinarith

lemma potential_step {κ t : ℕ} {B : Finset (Fin l)} {β : Fin l → ℕ} {b : Fin l} {r : ℕ}
    (hr1 : 1 ≤ r) (hrκ : r ≤ κ) (hrb : b ∈ B → r ≤ β b) (ht : (insert b B).card ≤ t) :
    potential κ t (insert b B) (Function.update β b (r - 1)) + 1 ≤ potential κ t B β := by
  unfold potential
  by_cases hb : b ∈ B
  · rw [insert_eq_of_mem hb] at ht ⊢
    rw [← add_sum_erase B _ hb, ← add_sum_erase B β hb, Function.update_self]
    have : ∑ x ∈ B.erase b, Function.update β b (r - 1) x = ∑ x ∈ B.erase b, β x :=
      sum_congr rfl fun a ha => Function.update_of_ne (ne_of_mem_erase ha) _ _
    rw [this]
    have := hrb hb
    omega
  · rw [sum_insert hb, card_insert_of_notMem hb, Function.update_self] at *
    have : ∑ x ∈ B, Function.update β b (r - 1) x = ∑ x ∈ B, β x :=
      sum_congr rfl fun a ha => Function.update_of_ne (by rintro rfl; exact hb ha) _ _
    rw [this]
    have h1 : t - B.card = (t - (B.card + 1)) + 1 := by omega
    rw [h1, Nat.mul_succ]
    omega

/-- The averaging step: if every element of a nonempty `T` is blocked with probability
more than `a`, some profile blocks more than `a |T|` elements of `T`. -/
lemma Dist.exists_blocks_many (μ : Dist MM) (T : Finset α) (hT : T.Nonempty) (a : ℝ)
    (h : ∀ c ∈ T, a < μ.prob c) :
    ∃ i, a * T.card < (T.filter fun c => (μ.Z i).Blocks c).card := by
  by_contra hcon
  push Not at hcon
  have hsum : ∑ c ∈ T, μ.prob c = ∑ i, μ.p i * (T.filter fun c => (μ.Z i).Blocks c).card := by
    unfold Dist.prob
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hlt : a * T.card < ∑ c ∈ T, μ.prob c := by
    have := sum_lt_sum_of_nonempty hT h
    simpa [mul_comm] using this
  have hle : ∑ i, μ.p i * (T.filter fun c => (μ.Z i).Blocks c).card ≤ a * T.card := by
    calc ∑ i, μ.p i * (T.filter fun c => (μ.Z i).Blocks c).card
        ≤ ∑ i, μ.p i * (a * T.card) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcon i) (μ.nonneg i)
      _ = a * T.card := by rw [← sum_mul, μ.sum_one, one_mul]
  linarith

/-- **Lemma 3.3** (chain lemma). Every `(B, β)`-chained set has size at most
`q(Φ(B, β))`, where `q(p) = ∑_{i ≤ p} (d/δ)^i`. -/
theorem chained_card_le (hL : MM.Loopless) {k t : ℕ} (hk : MM.RankLe k) (ht : MM.FreqLe' t)
    {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ (p : ℕ) (B : Finset (Fin l)) (β : Fin l → ℕ) (T : Finset α), B.card ≤ t →
      potential (min d k) t B β ≤ p → MM.Chained d δ B β T → (T.card : ℝ) ≤ qseq (d / δ) p := by
  have hr : (0 : ℝ) ≤ d / δ := div_nonneg (Nat.cast_nonneg d) hδ.le
  intro p
  induction p using Nat.strong_induction_on with
  | _ p IH =>
  intro B β T hBt hΦ hT
  cases hT with
  | nil => simpa using (zero_le_one.trans (one_le_qseq hr p))
  | @cons T0 x hT0 hxT0 hxE hμ =>
  rw [card_insert_of_notMem hxT0]
  rcases T0.eq_empty_or_nonempty with h0 | hne
  · simpa [h0] using one_le_qseq hr p
  obtain ⟨μ, hμ1, hμ2⟩ := hμ
  obtain ⟨i, hi⟩ := μ.exists_blocks_many T0 hne _ hμ2
  set S := T0.filter fun c => (μ.Z i).Blocks c with hS
  have hpos : (0 : ℝ) ≤ δ / d * T0.card := by positivity
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast hpos.trans_lt hi
  obtain ⟨c0, hc0⟩ := hSne
  have hc0' := (mem_filter.mp hc0)
  obtain ⟨b, hb⟩ := hc0'.2
  obtain ⟨hone, hsize, hresp, -⟩ := hμ1 i
  set J := (μ.Z i).Z b
  have hJne : J ≠ ∅ := Profile.ne_empty_of_mem_closure hL hb
  have hSF : S ⊆ T0.filter (· ∈ (MM.M b).closure J) := by
    intro c hc
    obtain ⟨hcT, a, ha⟩ := mem_filter.mp hc
    have hab : a = b := hone a b (Profile.ne_empty_of_mem_closure hL ha) hJne
    subst hab
    exact mem_filter.mpr ⟨hcT, ha⟩
  have hJ1 : 1 ≤ J.card := Finset.card_pos.mpr (ne_empty_iff_nonempty.mp hJne)
  have hJκ : J.card ≤ min d k :=
    le_min (((μ.Z i).card_le_size b).trans hsize) ((μ.Z i).card_le_rank hk b)
  have hJb : b ∈ B → J.card ≤ β b := fun h => hresp b h
  have hB't : (insert b B).card ≤ t := by
    refine le_trans (card_le_card ?_) (ht c0)
    intro a ha
    simp only [mem_filter, mem_univ, true_and]
    rcases mem_insert.mp ha with rfl | ha
    · exact (MM.M a).closure_subset_ground _ hb
    · exact hT0.mem_E c0 hc0'.1 a ha
  have hstep := potential_step hJ1 hJκ hJb hB't
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have hrest := hT0.restrict hL b J ((μ.Z i).indep b)
  have hIH := IH p' (by omega) _ _ _ hB't (by omega) hrest
  have hSle : (S.card : ℝ) ≤ (T0.filter (· ∈ (MM.M b).closure J)).card := by
    exact_mod_cast card_le_card hSF
  simp only [qseq]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have key : δ / d * T0.card < qseq (d / δ) p' := by linarith
  have : (T0.card : ℝ) < d / δ * qseq (d / δ) p' := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hdpos] at key
    rw [div_mul_eq_mul_div, lt_div_iff₀ hδ]
    linarith
  push_cast
  linarith

/-! ### The procedure `OnlineRep` (Algorithm 1) -/

variable (MM) in
/-- `Keep C x` holds iff `val(C, x) > δ / d`: some `d`-distribution over one-component
profiles avoids `x` and blocks every element of `C` with probability more than `δ / d`. -/
def Keep (d : ℕ) (δ : ℝ) (C : Finset α) (x : α) : Prop :=
  ∃ μ, MM.Witness d δ ∅ (fun _ => 0) C x μ

variable (MM) in
/-- One iteration of Algorithm 1. -/
def step (d : ℕ) (δ : ℝ) (C : Finset α) (x : α) : Finset α :=
  if MM.Keep d δ C x then insert x C else C

/-- The elements of `D` in order of nonincreasing weight. -/
def sortByWeight (D : Finset α) (w : α → ℝ) : List α :=
  D.toList.mergeSort fun a b => decide (w b ≤ w a)

variable (MM) in
/-- **Algorithm 1** (`OnlineRep(D, w)`): process `D` by nonincreasing weight and keep `x`
iff `val(C, x) > δ / d`. -/
def rep (d : ℕ) (δ : ℝ) (D : Finset α) (w : α → ℝ) : Finset α :=
  (sortByWeight D w).foldl (MM.step d δ) ∅

lemma sortByWeight_pairwise (D : Finset α) (w : α → ℝ) :
    (sortByWeight D w).Pairwise fun a b => w b ≤ w a := by
  have := List.pairwise_mergeSort (le := fun a b => decide (w b ≤ w a))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; linarith)
    (fun a b => by simpa using le_total (w b) (w a)) D.toList
  simpa [sortByWeight] using this

lemma mem_sortByWeight {D : Finset α} {w : α → ℝ} {x : α} : x ∈ sortByWeight D w ↔ x ∈ D := by
  simp [sortByWeight]

lemma foldl_step_superset (d : ℕ) (δ : ℝ) :
    ∀ (L : List α) (C : Finset α), C ⊆ L.foldl (MM.step d δ) C
  | [], C => Finset.Subset.refl C
  | x :: L, C => by
    simp only [List.foldl_cons]
    refine le_trans ?_ (foldl_step_superset d δ L _)
    unfold step; split_ifs <;> simp [subset_insert]

lemma foldl_step_subset (d : ℕ) (δ : ℝ) :
    ∀ (L : List α) (C : Finset α), L.foldl (MM.step d δ) C ⊆ C ∪ L.toFinset
  | [], C => by simp only [List.foldl_nil]; exact subset_union_left
  | x :: L, C => by
    simp only [List.foldl_cons]
    refine (foldl_step_subset d δ L _).trans ?_
    intro y hy
    simp only [mem_union, List.mem_toFinset, List.mem_cons] at hy ⊢
    unfold step at hy
    split_ifs at hy
    · rw [mem_insert] at hy; tauto
    · tauto

lemma foldl_step_chained {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ (L : List α) (C : Finset α), MM.Chained d δ ∅ (fun _ => 0) C →
      MM.Chained d δ ∅ (fun _ => 0) (L.foldl (MM.step d δ) C)
  | [], C, h => h
  | x :: L, C, h => by
    simp only [List.foldl_cons]
    apply foldl_step_chained hδ L
    unfold step
    split_ifs with hk
    · obtain ⟨μ, hμ1, hμ2⟩ := hk
      have hxC : x ∉ C := by
        intro hx
        have h1 := hμ2 x hx
        rw [Dist.prob_eq_zero_of_avoids (fun i => (hμ1 i).2.2.2)] at h1
        exact absurd h1 (not_lt.mpr (div_nonneg hδ (Nat.cast_nonneg d)))
      exact Chained.cons h hxC (by simp) ⟨μ, hμ1, hμ2⟩
    · exact h

lemma foldl_step_correct (d : ℕ) (δ : ℝ) (w : α → ℝ) :
    ∀ (L : List α) (C : Finset α), L.Pairwise (fun a b => w b ≤ w a) → ∀ o ∈ L,
      o ∈ L.foldl (MM.step d δ) C ∨ ∃ C', ¬ MM.Keep d δ C' o ∧
        C' ⊆ L.foldl (MM.step d δ) C ∧ ∀ c ∈ C', c ∈ C ∨ w o ≤ w c
  | [], _, _, o, ho => by simp at ho
  | x :: L, C, hL, o, ho => by
    simp only [List.foldl_cons]
    rw [List.pairwise_cons] at hL
    rcases List.mem_cons.mp ho with rfl | ho
    · by_cases hk : MM.Keep d δ C o
      · left
        apply foldl_step_superset
        simp [step, hk]
      · right
        refine ⟨C, hk, ?_, fun c hc => Or.inl hc⟩
        refine le_trans ?_ (foldl_step_superset d δ L _)
        unfold step; split_ifs <;> simp [subset_insert]
    · rcases foldl_step_correct d δ w L _ hL.2 o ho with h | ⟨C', hk, hsub, hC'⟩
      · exact Or.inl h
      · refine Or.inr ⟨C', hk, hsub, fun c hc => ?_⟩
        rcases hC' c hc with h | h
        · unfold step at h
          split_ifs at h
          · rcases mem_insert.mp h with h' | h
            · exact Or.inr (h' ▸ hL.1 o ho)
            · exact Or.inl h
          · exact Or.inl h
        · exact Or.inr h

lemma rep_subset (d : ℕ) (δ : ℝ) (D : Finset α) (w : α → ℝ) : MM.rep d δ D w ⊆ D := by
  intro x hx
  have := foldl_step_subset (MM := MM) d δ (sortByWeight D w) ∅ hx
  simpa [mem_sortByWeight] using this

/-- **Lemma 3.1.** The output of `OnlineRep(D, w)` is `(d, δ)`-representative. -/
theorem rep_isRep (hL : MM.Loopless) {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 ≤ δ)
    (D : Finset α) (w : α → ℝ) : MM.IsRep d δ D w (MM.rep d δ D w) := by
  refine ⟨rep_subset d δ D w, fun o ho μ hμd hμo => ?_⟩
  rcases foldl_step_correct (MM := MM) d δ w _ ∅ (sortByWeight_pairwise D w) o
      (mem_sortByWeight.mpr ho) with h | ⟨C', hk, hsub, hC'⟩
  · exact ⟨o, h, le_refl _, by rw [Dist.prob_eq_zero_of_avoids hμo]; exact hδ⟩
  · obtain ⟨hμ1, hμ2, hμ3⟩ := μ.oneComp_spec hL hμd
    have : ∃ c ∈ C', μ.oneComp.prob c ≤ δ / d := by
      by_contra hcon
      push Not at hcon
      exact hk ⟨μ.oneComp, fun j => ⟨(hμ1 j).1, (hμ1 j).2, by simp [Profile.Respects],
        hμ2 o hμo j⟩, hcon⟩
    obtain ⟨c, hc, hcp⟩ := this
    refine ⟨c, hsub hc, ?_, ?_⟩
    · rcases hC' c hc with h | h
      · simp at h
      · exact h
    · have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
      calc μ.prob c ≤ d * μ.oneComp.prob c := hμ3 c
        _ ≤ d * (δ / d) := mul_le_mul_of_nonneg_left hcp hdpos.le
        _ = δ := by field_simp

lemma rep_chained {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (D : Finset α) (w : α → ℝ) :
    MM.Chained d δ ∅ (fun _ => 0) (MM.rep d δ D w) :=
  foldl_step_chained hδ _ ∅ Chained.nil

/-- The size bound of Theorem 1.1: `|OnlineRep(D, w)| ≤ (d/δ + 1)^(tκ)`, `κ = min d k`. -/
theorem rep_card_le (hL : MM.Loopless) {k t : ℕ} (hk : MM.RankLe k) (ht : MM.FreqLe' t)
    {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) (D : Finset α) (w : α → ℝ) :
    ((MM.rep d δ D w).card : ℝ) ≤ (d / δ + 1) ^ (t * min d k) := by
  have h := chained_card_le hL hk ht hd hδ (t * min d k) ∅ (fun _ => 0) _ (by simp)
    (by simp [potential, mul_comm]) (rep_chained hδ.le D w)
  exact h.trans (qseq_le_pow (div_nonneg (Nat.cast_nonneg d) hδ.le) _)

/-- **Theorem 1.1** (combinatorial content). In a `t`-matchoid whose matroids are
loopless of rank at most `k`, every weighted `D` has a `(d, δ)`-representative subset of
size at most `(d/δ + 1)^(t min(d,k))`, namely the output of Algorithm 1. -/
theorem exists_small_rep (hL : MM.Loopless) {k t : ℕ} (hk : MM.RankLe k) (ht : MM.FreqLe' t)
    {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) (D : Finset α) (w : α → ℝ) :
    ∃ C, MM.IsRep d δ D w C ∧ (C.card : ℝ) ≤ (d / δ + 1) ^ (t * min d k) :=
  ⟨MM.rep d δ D w, rep_isRep hL hd hδ.le D w, rep_card_le hL hk ht hd hδ D w⟩

/-! ### Representatives avoiding a small set (Algorithm 2, Lemma 3.7) -/

variable (MM) in
/-- **Algorithm 2** (`LayeredRep(D, w, m)`): `m` disjoint layers of representatives. -/
def layered (d : ℕ) (δ : ℝ) (w : α → ℝ) : ℕ → Finset α → Finset α
  | 0, _ => ∅
  | m + 1, D => MM.rep d δ D w ∪ layered d δ w m (D \ MM.rep d δ D w)

lemma layered_subset (d : ℕ) (δ : ℝ) (w : α → ℝ) :
    ∀ (m : ℕ) (D : Finset α), MM.layered d δ w m D ⊆ D
  | 0, _ => by simp [layered]
  | m + 1, D => by
    simp only [layered]
    exact union_subset (rep_subset d δ D w)
      ((layered_subset d δ w m _).trans sdiff_subset)

/-- **Lemma 3.7.** For every `o ∈ D`, every `d`-distribution `μ` avoiding `o`, and every
set `X ∌ o` of fewer than `m` elements, some `y ∈ LayeredRep(D, w, m) \ X` has
`w(y) ≥ w(o)` and `μ[y] ≤ δ`. -/
theorem layered_spec (hL : MM.Loopless) {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 ≤ δ)
    (w : α → ℝ) : ∀ (m : ℕ) (D X : Finset α) (o : α), o ∈ D → o ∉ X → X.card < m →
      ∀ μ : Dist MM, μ.IsD d → μ.Avoids o →
        ∃ y ∈ MM.layered d δ w m D, y ∉ X ∧ w o ≤ w y ∧ μ.prob y ≤ δ
  | 0, _, _, _, _, _, hX, _, _, _ => absurd hX (Nat.not_lt_zero _)
  | m + 1, D, X, o, hoD, hoX, hX, μ, hμd, hμo => by
    simp only [layered]
    set C := MM.rep d δ D w
    by_cases hoC : o ∈ C
    · exact ⟨o, mem_union_left _ hoC, hoX, le_refl _,
        by rw [Dist.prob_eq_zero_of_avoids hμo]; exact hδ⟩
    obtain ⟨y, hyC, hwy, hpy⟩ := (rep_isRep hL hd hδ D w).2 o hoD μ hμd hμo
    by_cases hyX : y ∉ X
    · exact ⟨y, mem_union_left _ hyC, hyX, hwy, hpy⟩
    push Not at hyX
    have hX' : (X \ C).card < m := by
      have : (X \ C).card < X.card :=
        card_lt_card ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hyX)).2 hyC⟩
      omega
    obtain ⟨y', hy', hy'X, hw', hp'⟩ := layered_spec hL hd hδ w m (D \ C) (X \ C) o
      (mem_sdiff.mpr ⟨hoD, hoC⟩) (fun h => hoX (mem_sdiff.mp h).1) hX' μ hμd hμo
    have hy'C : y' ∉ C := (mem_sdiff.mp (layered_subset d δ w m _ hy')).2
    exact ⟨y', mem_union_right _ hy', fun h => hy'X (mem_sdiff.mpr ⟨h, hy'C⟩), hw', hp'⟩

theorem layered_card_le (hL : MM.Loopless) {k t : ℕ} (hk : MM.RankLe k) (ht : MM.FreqLe' t)
    {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) (w : α → ℝ) :
    ∀ (m : ℕ) (D : Finset α), ((MM.layered d δ w m D).card : ℝ) ≤ m * (d / δ + 1) ^ (t * min d k)
  | 0, _ => by simp [layered]
  | m + 1, D => by
    simp only [layered]
    have h1 := rep_card_le hL hk ht hd hδ D w
    have h2 := layered_card_le hL hk ht hd hδ w m (D \ MM.rep d δ D w)
    have h3 : ((MM.rep d δ D w ∪ MM.layered d δ w m (D \ MM.rep d δ D w)).card : ℝ) ≤
        (MM.rep d δ D w).card + (MM.layered d δ w m (D \ MM.rep d δ D w)).card := by
      exact_mod_cast card_union_le _ _
    push_cast
    linarith

end Matchoid

end

end MatchoidFPT
