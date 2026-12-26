module

public import Mathlib

@[expose] public section

/-!
# Fixed-parameter approximation for submodular maximization over matchoids: statement

This file is the statement surface of the formalization. It holds, verbatim, every definition
that the statements of Theorem 1.1 use (the same text is the library module
`MatchoidFPT.Defs`), followed by the two advertised theorems. The proofs are in `Solution.lean`
and the library `MatchoidFPT`.

Paper: Tanmay Inamdar, "A (1-1/e-ε) FPT Approximation for Submodular Maximization over Matroid
Intersections, and Applications" (2026). Section numbers below refer to it.
-/

namespace MatchoidFPT

/-! ### From `Submodular.lean` -/

open Finset
variable {α : Type*} [DecidableEq α]
/-- A set function `f` is submodular if `f (A ∪ B) + f (A ∩ B) ≤ f A + f B`. -/
def Submodular (f : Finset α → ℝ) : Prop :=
  ∀ A B : Finset α, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

/-- The marginal value of `x` with respect to `A`. -/
def marginal (f : Finset α → ℝ) (x : α) (A : Finset α) : ℝ :=
  f (insert x A) - f A

/-! ### From `Matchoid.lean` -/

/-- A matchoid on `α`: a finite family of matroids, the `a`-th with ground set `(M a).E`. -/
structure Matchoid (α : Type*) (l : ℕ) where
  M : Fin l → Matroid α

namespace Matchoid
variable {α : Type*} {l : ℕ} (MM : Matchoid α l)
/-- `S` is feasible if `S ∩ E_a` is independent in `M_a` for every `a`. -/
def Indep (S : Set α) : Prop := ∀ a, (MM.M a).Indep (S ∩ (MM.M a).E)

end Matchoid
/-! ### From `RepSet.lean` -/

open Finset Classical
noncomputable section
namespace Matchoid
variable {α : Type*} {l : ℕ} (MM : Matchoid α l)
/-- `t`-matchoid: every element lies in at most `t` ground sets. -/
def FreqLe' (t : ℕ) : Prop := ∀ x : α, (univ.filter fun a => x ∈ (MM.M a).E).card ≤ t

variable {MM}
end Matchoid
end
/-! ### From `Residual.lean` -/

open Finset Classical
noncomputable section
namespace Matchoid
variable {α : Type*} {l : ℕ} (MM : Matchoid α l)
/-- A finite set is feasible if `S ∩ E_a` is independent in every `M_a`. -/
def Feasible (S : Finset α) : Prop := MM.Indep (S : Set α)

/-- `x ∈ U_A`: `x ∉ A` and `A + x` is feasible. -/
def Addable (A : Finset α) (x : α) : Prop := x ∉ A ∧ MM.Feasible (insert x A)

variable {MM}
variable (MM)
/-- The ground set `E_a ∩ U_A` of the `a`-th residual matroid. -/
def resGround (A : Finset α) (a : Fin l) : Set α := (MM.M a).E ∩ {x | MM.Addable A x}

/-- Independence in the `a`-th residual matroid. -/
def ResIndep (A : Finset α) (s : ℕ) (a : Fin l) (I : Set α) : Prop :=
  I ⊆ MM.resGround A a ∧ (MM.M a).Indep (I ∪ ((A : Set α) ∩ (MM.M a).E)) ∧ I.encard ≤ s

variable {MM}
lemma resGround_disjoint (A : Finset α) (a : Fin l) {I : Set α} (hI : I ⊆ MM.resGround A a) :
    Disjoint I ((A : Set α) ∩ (MM.M a).E) := by
  rw [Set.disjoint_left]
  intro x hxI hxA
  exact (hI hxI).2.1 (by simpa using hxA.1)

/-- The `a`-th matroid of `𝕄_{A,s}`. -/
def resMatroid (A : Finset α) (hA : MM.Feasible A) (s : ℕ) (a : Fin l) : Matroid α :=
  (IndepMatroid.ofBddAugment (MM.resGround A a) (MM.ResIndep A s a)
    (indep_empty := ⟨Set.empty_subset _, by simpa using hA a, by simp⟩)
    (indep_subset := fun I J hJ hIJ => ⟨hIJ.trans hJ.1,
      hJ.2.1.subset (Set.union_subset_union_left _ hIJ), (Set.encard_le_encard hIJ).trans hJ.2.2⟩)
    (indep_aug := by
      intro I J hI hJ hIJ
      have hCfin : ((A : Set α) ∩ (MM.M a).E).encard ≠ ⊤ :=
        ((A.finite_toSet.subset Set.inter_subset_left).encard_lt_top).ne
      have hlt : (I ∪ ((A : Set α) ∩ (MM.M a).E)).encard <
          (J ∪ ((A : Set α) ∩ (MM.M a).E)).encard := by
        rw [Set.encard_union_eq (resGround_disjoint A a hI.1),
          Set.encard_union_eq (resGround_disjoint A a hJ.1)]
        exact (ENat.add_lt_add_iff_right hCfin).mpr hIJ
      obtain ⟨e, he, heI⟩ := hI.2.1.exists_insert_of_encard_lt hJ.2.1 hlt
      have heJ : e ∈ J := by
        rcases (Set.mem_union _ _ _).mp he.1 with h | h
        · exact h
        · exact absurd (Set.mem_union_right _ h) he.2
      have heI' : e ∉ I := fun h => he.2 (Set.mem_union_left _ h)
      refine ⟨e, heJ, heI', Set.insert_subset (hJ.1 heJ) hI.1, ?_, ?_⟩
      · rwa [Set.insert_union]
      · rw [Set.encard_insert_of_notMem heI']
        exact (Order.add_one_le_of_lt hIJ).trans hJ.2.2)
    (indep_bdd := ⟨s, fun I hI => hI.2.2⟩)
    (subset_ground := fun I hI => hI.1)).matroid

lemma resMatroid_indep_iff (A : Finset α) (hA : MM.Feasible A) (s : ℕ) (a : Fin l) (I : Set α) :
    (resMatroid A hA s a).Indep I ↔ MM.ResIndep A s a I := Iff.rfl

/-- The residual matchoid `𝕄_{A,s}`. -/
def residual (A : Finset α) (hA : MM.Feasible A) (s : ℕ) : Matchoid α l :=
  ⟨resMatroid A hA s⟩

end Matchoid
end
/-! ### From `Cost.lean` -/

open Finset
/-- The cost of a computation. -/
@[ext]
structure Tally where
  q : ℕ
  lp : ℕ
  sz : ℕ

namespace Tally
instance : Zero Tally := ⟨⟨0, 0, 0⟩⟩

instance : Add Tally := ⟨fun x y => ⟨x.q + y.q, x.lp + y.lp, max x.sz y.sz⟩⟩

end Tally
/-- A computation with a value and a cost. -/
structure Counted (β : Type*) where
  val : β
  cost : Tally

namespace Counted
variable {β γ : Type*}
/-- A free computation. -/
def ret (b : β) : Counted β := ⟨b, 0⟩

/-- Sequencing: costs add up. -/
def bind (m : Counted β) (f : β → Counted γ) : Counted γ :=
  ⟨(f m.val).val, m.cost + (f m.val).cost⟩

@[simp] lemma ret_val (b : β) : (ret b).val = b := rfl

@[simp] lemma ret_cost (b : β) : (ret b).cost = 0 := rfl

@[simp] lemma bind_val (m : Counted β) (f : β → Counted γ) : (m.bind f).val = (f m.val).val := rfl

@[simp] lemma bind_cost (m : Counted β) (f : β → Counted γ) :
    (m.bind f).cost = m.cost + (f m.val).cost := rfl

/-- One oracle query, whose answer is `b`. -/
def tick (b : β) : Counted β := ⟨b, ⟨1, 0, 0⟩⟩

@[simp] lemma tick_val (b : β) : (tick b).val = b := rfl

@[simp] lemma tick_cost (b : β) : (tick b).cost = ⟨1, 0, 0⟩ := rfl

/-- Filter a finite set with a counted predicate. -/
def filterL (P : β → Counted Bool) : List β → Counted (List β)
  | [] => ret []
  | x :: L => (P x).bind fun b => (filterL P L).bind fun L' => ret (if b then x :: L' else L')

/-- Filter a `Finset` with a counted predicate (in the order of `Finset.toList`). -/
noncomputable def filter [DecidableEq β] (s : Finset β) (P : β → Counted Bool) :
    Counted (Finset β) :=
  (filterL P s.toList).bind fun L => ret L.toFinset

end Counted
/-! ### From `RepLP.lean` -/

open Finset Classical
noncomputable section
namespace Matchoid
variable {α : Type*} {l : ℕ}
variable (MM : Matchoid α l)
/-- The matroids whose ground sets contain `x`. -/
def Lset (x : α) : Finset (Fin l) := univ.filter fun a => x ∈ (MM.M a).E

variable {MM}
end Matchoid
end
/-! ### From `RepCost.lean` -/

open Finset Classical
noncomputable section
namespace Matchoid
variable {α : Type*} {l : ℕ}
/-- Access to the independence oracles of the matchoid `N`: a query costs at most one step. -/
structure IndOracle (N : Matchoid α l) where
  ind : Fin l → Finset α → Counted Bool
  ind_val : ∀ a S, (ind a S).val = decide ((N.M a).Indep (S : Set α))
  ind_cost : ∀ a S, (ind a S).cost.q ≤ 1 ∧ (ind a S).cost.lp = 0 ∧ (ind a S).cost.sz = 0

variable {N : Matchoid α l} (O : IndOracle N)
/-- Does the column `(a, Z)` (with `Z` independent) block `y`? One query. -/
def blocksQ (a : Fin l) (Z : Finset α) (y : α) : Counted Bool :=
  if y ∈ (N.M a).E then
    if y ∈ Z then Counted.ret true else (O.ind a (insert y Z)).bind fun b => Counted.ret (!b)
  else Counted.ret false

end Matchoid
end
/-! ### From `Search.lean` -/

open Finset Classical
noncomputable section
namespace Matchoid
variable {α : Type*} [Fintype α] {l : ℕ}
section Defs
variable {s lam : ℕ}
/-- The random solution `R = {τ_i(J_i) : τ_i(J_i) ≠ ⊥}`. -/
def Rset (τ : Fin s → Fin lam → Option α) (J : Fin s → Fin lam) : Finset α :=
  univ.biUnion fun i => (τ i (J i)).toFinset

/-- `R_{-i}`, the random solution without slot `i`. -/
def Rminus (τ : Fin s → Fin lam → Option α) (i : Fin s) (J : Fin s → Fin lam) : Finset α :=
  (univ.erase i).biUnion fun a => (τ a (J a)).toFinset

/-- The expectation over a uniform `J : Fin s → Fin λ`. -/
def expect (X : (Fin s → Fin lam) → ℝ) : ℝ := (∑ J, X J) / (lam : ℝ) ^ s

/-- The weight `w(x) = E[g(x | R_{-i})]`, where `g(S) = f(A ∪ S)`. -/
def weight (f : Finset α → ℝ) (A : Finset α) (τ : Fin s → Fin lam → Option α) (i : Fin s)
    (x : α) : ℝ :=
  expect fun J => marginal f x (A ∪ Rminus τ i J)

/-- The slot of update number `n`. -/
def slotOf [NeZero s] (n : ℕ) : Fin s := Fin.ofNat s n

/-- The round of update number `n`. -/
def roundOf (s : ℕ) [NeZero lam] (n : ℕ) : Fin lam := Fin.ofNat lam (n / s)

/-- Write `y` on ticket `j` of slot `i`. -/
def upd (τ : Fin s → Fin lam → Option α) (i : Fin s) (j : Fin lam) (y : α) :
    Fin s → Fin lam → Option α :=
  Function.update τ i (Function.update (τ i) j (some y))

variable (MM : Matchoid α l) (f : Finset α → ℝ) (d : ℕ) (δ : ℝ)
end Defs
section Analysis
variable {s lam : ℕ}
variable {MM : Matchoid α l}
variable (MM) (f : Finset α → ℝ) (d : ℕ) (δ : ℝ)
end Analysis
end Matchoid
end
/-! ### From `SearchCost.lean` -/

open Finset Classical
noncomputable section
namespace Counted
variable {ι β : Type*}
/-- Run a computation for every element of a list and collect the answers. -/
def seqL (g : ι → Counted β) : List ι → Counted (List β)
  | [] => ret []
  | x :: L => (g x).bind fun b => (seqL g L).bind fun bs => ret (b :: bs)

/-- The sum of counted reals over a finite set. -/
def sumF (s : Finset ι) (g : ι → Counted ℝ) : Counted ℝ :=
  (seqL g s.toList).bind fun bs => ret bs.sum

/-- The table with entries `bs` at the keys `L`. -/
def tableOf [DecidableEq ι] : List ι → List ℝ → ι → ℝ
  | x :: L, b :: bs => Function.update (tableOf L bs) x b
  | _, _ => 0

/-- Tabulate a counted real function on a finite set. -/
def table [DecidableEq ι] (s : Finset ι) (g : ι → Counted ℝ) : Counted (ι → ℝ) :=
  (seqL g s.toList).bind fun bs => ret (tableOf s.toList bs)

/-- The union of counted finite sets over a finite set. -/
def biUnionC [DecidableEq β] (s : Finset ι) (g : ι → Counted (Finset β)) : Counted (Finset β) :=
  (seqL g s.toList).bind fun bs => ret (bs.foldr (· ∪ ·) ∅)

/-- Does a counted predicate hold on all of a finite set? -/
def allC (s : Finset ι) (P : ι → Counted Bool) : Counted Bool :=
  (seqL P s.toList).bind fun bs => ret (bs.all id)

end Counted
namespace Tally
end Tally
namespace Matchoid
variable {α : Type*} {l : ℕ}
variable [Fintype α] (MM : Matchoid α l)
/-- `S ∩ E_a`. -/
def interE (S : Finset α) (a : Fin l) : Finset α := S.filter (· ∈ (MM.M a).E)

lemma coe_interE (S : Finset α) (a : Fin l) :
    ((MM.interE S a : Finset α) : Set α) = (S : Set α) ∩ (MM.M a).E := by
  ext x; simp [interE]

/-- The feasibility test of `S`: one query in every matroid whose ground set meets `S`. -/
def feasC (S : Finset α) : Counted Bool :=
  Counted.allC (S.biUnion MM.Lset) fun a =>
    Counted.tick (decide ((MM.M a).Indep (MM.interE S a : Set α)))

/-- Is `x ∈ U_A`? For feasible `A`, one query in every matroid that contains `x`. -/
def addC (A : Finset α) (x : α) : Counted Bool :=
  if x ∈ A then Counted.ret false else
    Counted.allC (MM.Lset x) fun a =>
      Counted.tick (decide ((MM.M a).Indep (MM.interE (insert x A) a : Set α)))

/-- The set `U_A`, at most `tn` queries for feasible `A`. -/
def uC (A : Finset α) : Counted (Finset α) := Counted.filter univ (MM.addC A)

/-- The independence oracle of `𝕄_{A,s}`: with `U_A` known, a query in `𝕄_{A,s}` is one
query `A ∩ E_a ∪ S` in `𝕄`. -/
def resOracle (A : Finset α) (hA : MM.Feasible A) (s : ℕ) : IndOracle (MM.residual A hA s) where
  ind a S :=
    if ((S : Set α) ⊆ MM.resGround A a ∧ S.card ≤ s) then
      Counted.tick (decide ((MM.M a).Indep ((S ∪ MM.interE A a : Finset α) : Set α)))
    else Counted.ret false
  ind_val a S := by
    change _ = decide ((resMatroid A hA s a).Indep (S : Set α))
    rw [resMatroid_indep_iff]
    unfold ResIndep
    rw [Set.encard_coe_eq_coe_finsetCard, coe_union, coe_interE]
    by_cases h : (S : Set α) ⊆ MM.resGround A a ∧ S.card ≤ s
    · simp only [h, and_self, if_true, Counted.tick_val, true_and]
      simp [h.1, h.2]
    · rw [if_neg h]
      simp only [Counted.ret_val]
      symm
      rw [decide_eq_false_iff_not]
      rintro ⟨h1, -, h3⟩
      exact h ⟨h1, by exact_mod_cast h3⟩
  ind_cost a S := by
    split_ifs
    · exact ⟨Nat.le_refl 1, rfl, rfl⟩
    · exact ⟨Nat.zero_le 1, rfl, rfl⟩

variable (f : Finset α → ℝ)
/-- The weight `w(x) = E[g(x | R_{-i})]`, by `2λ^s` value queries. -/
def weightC {s lam : ℕ} (A : Finset α) (τ : Fin s → Fin lam → Option α) (i : Fin s) (x : α) :
    Counted ℝ :=
  Counted.sumF univ fun J =>
    (Counted.tick (f (insert x (A ∪ Rminus τ i J)))).bind fun a =>
    (Counted.tick (f (A ∪ Rminus τ i J))).bind fun b => Counted.ret ((a - b) / (lam : ℝ) ^ s)

variable (d : ℕ) (δ : ℝ)
variable {MM f d δ}
end Matchoid
end
/-! ### From `NoRestart.lean` -/

open Finset Classical
noncomputable section
namespace Matchoid
variable {α : Type*} [Fintype α] {l : ℕ}
lemma feasible_empty (MM : Matchoid α l) : MM.Feasible ∅ := by
  simp [Feasible, Matchoid.Indep, (MM.M _).empty_indep]

section Defs
variable {s lam : ℕ} (MM : Matchoid α l) (f : Finset α → ℝ) (d : ℕ) (δ : ℝ)
end Defs
section Branch
variable {s lam : ℕ} [NeZero s] [NeZero lam] (MM : Matchoid α l) (f : Finset α → ℝ) (d : ℕ)
end Branch
end Matchoid
end
/-! ### From `Cand.lean` -/

open Finset Classical
noncomputable section
namespace Matchoid
variable {α : Type*} [Fintype α] {l : ℕ} (N : Matchoid α l)
/-- The closure `cl_a(X)` as a finite set. -/
def clF (a : Fin l) (X : Finset α) : Finset α := univ.filter fun y => y ∈ (N.M a).closure X

variable {N}
end Matchoid
end
/-! ### From `CandRep.lean` -/

open Finset Classical
noncomputable section
namespace Matchoid
variable {α : Type*} [Fintype α] {l : ℕ} (N : Matchoid α l)
/-- A descriptor of a flat: `inl y` is `{y}`, and `inr (a, I)` is `cl_a(I)`. -/
abbrev Desc (α : Type*) (l : ℕ) := α ⊕ (Fin l × Finset α)

/-- The flat of a descriptor. -/
def dflat : Desc α l → Finset α
  | .inl y => {y}
  | .inr (a, I) => N.clF a I

/-- A descriptor `inr (a, I)` is valid if `I` is independent in `M_a`. -/
def dvalid : Desc α l → Prop
  | .inl _ => True
  | .inr (a, I) => (N.M a).Indep (I : Set α)

/-- The descriptors for `Y`, in a fixed order: `{y}` for `y ∈ Y`, then `(a, I)` with
`∅ ≠ I ⊆ Y ∩ E_a` and `|I| ≤ k`. -/
def descs (k : ℕ) (Y : Finset α) : List (Desc α l) :=
  Y.toList.map Sum.inl ++
    (List.finRange l).flatMap fun a =>
      (((Y.filter (· ∈ (N.M a).E)).powerset.filter fun I => I.Nonempty ∧ I.card ≤ k).toList.map
        fun I => Sum.inr (a, I))

/-- The condition of the loop of `Peel` for a descriptor. -/
def cond (q : ℕ) (x : α) (Y : Finset α) (D : Desc α l) : Prop :=
  N.dvalid D ∧ x ∉ N.dflat D ∧ Y.card ≤ q * (N.dflat D ∩ Y).card

/-- `Peel` with fuel. -/
def peelF (k q : ℕ) (x : α) : ℕ → Finset α → Bool
  | 0, Y => decide (Y = ∅)
  | n + 1, Y =>
    if Y = ∅ then true else
      match (N.descs k Y).find? (fun D => decide (N.cond q x Y D)) with
      | none => false
      | some D => peelF k q x n (Y \ N.dflat D)

/-- `Peel(Y, x)`: does `x` pass against `Y`? -/
def peel (k q : ℕ) (x : α) (Y : Finset α) : Bool := N.peelF k q x Y.card Y

/-- The loop of `Rep` with fuel: `L` lists the chosen elements (last chosen first) and `P` the
eligible ones. -/
def repF (k q : ℕ) (w : α → ℝ) : ℕ → List α → Finset α → List α
  | 0, L, _ => L
  | n + 1, L, P =>
    if hP : P.Nonempty then
      repF k q w n ((P.exists_max_image w hP).choose :: L)
        ((P.erase (P.exists_max_image w hP).choose).filter
          fun y => N.peel k q y ((P.exists_max_image w hP).choose :: L).toFinset = true)
    else L

/-- The chosen elements of `Rep(D, w)`, last chosen first. -/
def repList (k q : ℕ) (D : Finset α) (w : α → ℝ) : List α := N.repF k q w D.card [] D

/-- **Algorithm 1**, `Rep(D, w)`. -/
def rep' (k q : ℕ) (D : Finset α) (w : α → ℝ) : Finset α := (N.repList k q D w).toFinset

variable {N}
end Matchoid
end
/-! ### From `CandCost.lean` -/

open Finset Classical
noncomputable section
namespace Matchoid
variable {α : Type*} [Fintype α] {l : ℕ} {N : Matchoid α l} (O : IndOracle N)
namespace Counted
variable {β : Type*}
/-- The first element of a list that satisfies a counted predicate. -/
def findC (P : β → Counted Bool) : List β → Counted (Option β)
  | [] => MatchoidFPT.Counted.ret none
  | x :: L => (P x).bind fun b => if b then MatchoidFPT.Counted.ret (some x) else findC P L

end Counted
/-- The condition of the loop of `Peel` for one descriptor. -/
def condC (q : ℕ) (x : α) (Y : Finset α) : Desc α l → Counted Bool
  | .inl y => Counted.ret (decide (x ≠ y ∧ Y.card ≤ q * ({y} ∩ Y).card))
  | .inr (a, I) => (O.ind a I).bind fun b =>
      if b then (blocksQ O a I x).bind fun bx =>
        if bx then Counted.ret false else
          (Counted.filter Y (blocksQ O a I)).bind fun Z =>
            Counted.ret (decide (Y.card ≤ q * Z.card))
      else Counted.ret false

/-- A bound on the number of descriptors for a set of size `c`. -/
def descBound (t k c : ℕ) : ℕ := c + t * c * (c + 1) ^ k

/-- `Peel` with fuel, as a counted computation. -/
def peelFC (k q : ℕ) (x : α) : ℕ → Finset α → Counted Bool
  | 0, Y => Counted.ret (decide (Y = ∅))
  | n + 1, Y =>
    if Y = ∅ then Counted.ret true else
      (Counted.findC (condC O q x Y) (N.descs k Y)).bind fun r =>
        match r with
        | none => Counted.ret false
        | some D => peelFC k q x n (Y \ N.dflat D)

/-- `Peel(Y, x)` as a counted computation. -/
def peelC (k q : ℕ) (x : α) (Y : Finset α) : Counted Bool := peelFC O k q x Y.card Y

/-- The cost of one test against a set of size at most `c`. -/
def peelBound (t k c : ℕ) : ℕ := c * (descBound t k c * (c + 2))

/-- The loop of `Rep` with fuel, as a counted computation. -/
def repFC (k q : ℕ) (w : α → ℝ) : ℕ → List α → Finset α → Counted (List α)
  | 0, L, _ => Counted.ret L
  | n + 1, L, P =>
    if hP : P.Nonempty then
      (Counted.filter (P.erase (P.exists_max_image w hP).choose) fun y =>
          peelC O k q y ((P.exists_max_image w hP).choose :: L).toFinset).bind fun P' =>
        repFC k q w n ((P.exists_max_image w hP).choose :: L) P'
    else Counted.ret L

/-- `Rep(D, w)` as a counted computation. -/
def repC' (k q : ℕ) (D : Finset α) (w : α → ℝ) : Counted (Finset α) :=
  (repFC O k q w D.card [] D).bind fun L => Counted.ret L.toFinset

end Matchoid
end
/-! ### From `Exact.lean` -/

open Finset Classical
noncomputable section
namespace Matchoid
variable {α : Type*} [Fintype α] {l : ℕ}
section Defs
variable (MM : Matchoid α l) (f : Finset α → ℝ) (q : ℕ) (δ : ℝ)
/-- The reserve set `C₀ = Rep(U_∅, 0)`, computed in `𝕄_{∅,k}` with the parameter `q`. -/
def reserve (k : ℕ) : Finset α :=
  (MM.residual ∅ MM.feasible_empty k).rep' k q (univ.filter fun x => MM.Addable ∅ x) (fun _ => 0)

variable {s lam : ℕ}
/-- The domain `D_i`: elements of `U_A \ C₀` that are not an entry of a row other than `i`. -/
def xdomain (A C0 : Finset α) (τ : Fin s → Fin lam → Option α) (i : Fin s) : Finset α :=
  univ.filter fun x => MM.Addable A x ∧ x ∉ C0 ∧ ∀ a, a ≠ i → ∀ j, τ a j ≠ some x

/-- The candidates `Rep(D_i, w)` of update number `n`, computed in `𝕄_{A,s}` (whose matroids
have rank at most `s`) with the parameter `q`. -/
def xcand [NeZero s] [NeZero lam] (A : Finset α) (hA : MM.Feasible A) (C0 : Finset α)
    (τ : Fin s → Fin lam → Option α) (n : ℕ) : Finset α :=
  (MM.residual A hA s).rep' s q (MM.xdomain A C0 τ (slotOf n)) (weight f A τ (slotOf n))

/-- The sets examined at a leaf: the feasible sets `A ∪ R ∪ Y` of size `k` with
`Y ⊆ C₀ \ A` and `|Y| ≤ s`, over all outcomes of `R`. -/
def xleaves (k : ℕ) (A C0 : Finset α) (τ : Fin s → Fin lam → Option α) : Finset (Finset α) :=
  ((univ : Finset (Fin s → Fin lam)).biUnion fun J =>
    ((C0 \ A).powerset.filter fun Y => Y.card ≤ s).image fun Y => A ∪ Rset τ J ∪ Y).filter
    fun S => MM.Feasible S ∧ S.card = k

/-- `Fill(τ, i, j)` with `m` updates remaining: the branches of the candidates and the blank
branch. -/
def xfill [NeZero s] [NeZero lam] (k : ℕ) (A : Finset α) (hA : MM.Feasible A) (C0 : Finset α) :
    ℕ → (Fin s → Fin lam → Option α) → Finset (Finset α)
  | 0, τ => MM.xleaves k A C0 τ
  | m + 1, τ =>
    ((MM.xcand f q A hA C0 τ (s * lam - (m + 1))).biUnion fun y =>
      xfill k A hA C0 m (upd τ (slotOf (s * lam - (m + 1))) (roundOf s (s * lam - (m + 1))) y)) ∪
    xfill k A hA C0 m τ

/-- `Search(A)` (Algorithm 3): the set of examined solutions, with `s = k - |A|` rows. -/
def xsearch (k lam : ℕ) [NeZero lam] (C0 A : Finset α) : Finset (Finset α) :=
  if hA : MM.Feasible A then
    if hs : k - A.card = 0 then {A} else
      haveI : NeZero (k - A.card) := ⟨hs⟩
      MM.xfill f q (s := k - A.card) (lam := lam) k A hA C0 ((k - A.card) * lam)
        fun _ _ => none
  else ∅

/-- The guesses `A ⊆ C₀`: the feasible subsets of size at most `k`. -/
def guesses (k : ℕ) (C0 : Finset α) : Finset (Finset α) :=
  C0.powerset.filter fun A => MM.Feasible A ∧ A.card ≤ k

/-- All sets examined by the algorithm. -/
def xexamined (k lam : ℕ) [NeZero lam] : Finset (Finset α) :=
  (MM.guesses k (MM.reserve q k)).biUnion fun A =>
    MM.xsearch f q k lam (MM.reserve q k) A

/-- **The algorithm of Theorem 1.1**: a set of maximum value among the examined sets that are
feasible and have size `k` (`none` if there is none). -/
def xalgorithm (k lam : ℕ) [NeZero lam] : Option (Finset α) :=
  let T := (MM.xexamined f q k lam).filter fun S => MM.Feasible S ∧ S.card = k
  if h : T.Nonempty then some (T.exists_max_image f h).choose else none

end Defs
section Branch
variable {s lam : ℕ} [NeZero s] [NeZero lam] (MM : Matchoid α l) (f : Finset α → ℝ) (q : ℕ)
end Branch
end Matchoid
end
/-! ### From `Params.lean` -/

open Real
namespace Matchoid
/-- The parameter `q` of the candidate sets. -/
noncomputable def qParam (t k lam : ℕ) : ℕ :=
  ⌈13 * (((t + 1) * k : ℕ) : ℝ) ^ 2 * (4 * k * (lam : ℝ) ^ 3) *
    Real.log ((((t + 1) * k : ℕ) : ℝ) * (4 * k * (lam : ℝ) ^ 3))⌉₊

end Matchoid
/-! ### From `ExactCost.lean` -/

open Finset Classical
noncomputable section
namespace Matchoid
variable {α : Type*} [Fintype α] {l : ℕ} (MM : Matchoid α l) (f : Finset α → ℝ) (q : ℕ)
section Programs
variable {s lam : ℕ}
/-- The candidates of update number `n`: the weights on `D_i` and `Rep(D_i, w)` in `𝕄_{A,s}`. -/
def xcandC [NeZero s] [NeZero lam] (A : Finset α) (hA : MM.Feasible A) (C0 : Finset α)
    (τ : Fin s → Fin lam → Option α) (n : ℕ) : Counted (Finset α) :=
  (Counted.table (MM.xdomain A C0 τ (slotOf n)) (weightC f A τ (slotOf n))).bind fun w =>
    repC' (MM.resOracle A hA s) s q (MM.xdomain A C0 τ (slotOf n)) w

/-- A leaf: the feasibility tests of the sets `A ∪ R ∪ Y` of size `k`. -/
def xleafC (k : ℕ) (A C0 : Finset α) (τ : Fin s → Fin lam → Option α) :
    Counted (Finset (Finset α)) :=
  Counted.filter ((univ : Finset (Fin s → Fin lam)).biUnion fun J =>
      ((C0 \ A).powerset.filter fun Y => Y.card ≤ s).image fun Y => A ∪ Rset τ J ∪ Y)
    fun S => if S.card = k then MM.feasC S else Counted.ret false

/-- `Fill` as a counted computation. -/
def xfillC [NeZero s] [NeZero lam] (k : ℕ) (A : Finset α) (hA : MM.Feasible A)
    (C0 : Finset α) : ℕ → (Fin s → Fin lam → Option α) → Counted (Finset (Finset α))
  | 0, τ => MM.xleafC k A C0 τ
  | m + 1, τ =>
    (MM.xcandC f q A hA C0 τ (s * lam - (m + 1))).bind fun C =>
    (Counted.biUnionC C fun y =>
      xfillC k A hA C0 m (upd τ (slotOf (s * lam - (m + 1))) (roundOf s (s * lam - (m + 1))) y)).bind
      fun X => (xfillC k A hA C0 m τ).bind fun Y => Counted.ret (X ∪ Y)

end Programs
/-- `Search(A)` as a counted computation: `U_A`, then `Fill`. -/
def xsearchC (k lam : ℕ) [NeZero lam] (C0 A : Finset α) : Counted (Finset (Finset α)) :=
  if hA : MM.Feasible A then
    if hs : k - A.card = 0 then Counted.ret {A} else
      haveI : NeZero (k - A.card) := ⟨hs⟩
      (MM.uC A).bind fun _ =>
        MM.xfillC f q (s := k - A.card) (lam := lam) k A hA C0 ((k - A.card) * lam)
          fun _ _ => none
  else Counted.ret ∅

/-- The reserve set: `U_∅`, then `Rep(U_∅, 0)` in `𝕄_{∅,k}`. -/
def reserveC (k : ℕ) : Counted (Finset α) :=
  (MM.uC ∅).bind fun D => repC' (MM.resOracle ∅ MM.feasible_empty k) k q D (fun _ => 0)

/-- The guesses: the feasibility tests of the sets `A ⊆ C₀` with `|A| ≤ k`. -/
def guessesC (k : ℕ) (C0 : Finset α) : Counted (Finset (Finset α)) :=
  Counted.filter (C0.powerset.filter fun A => A.card ≤ k) MM.feasC

/-- The algorithm of Theorem 1.1 as a counted computation. -/
def xalgorithmC (k lam : ℕ) [NeZero lam] : Counted (Option (Finset α)) :=
  (MM.reserveC q k).bind fun C0 =>
  (MM.guessesC k C0).bind fun G =>
  (Counted.biUnionC G (MM.xsearchC f q k lam C0)).bind fun T =>
  (Counted.seqL (fun S => Counted.tick (f S)) T.toList).bind fun _ =>
  Counted.ret (if h : T.Nonempty then some (T.exists_max_image f h).choose else none)

section Val
variable {MM f q}
variable (MM f q)
end Val
/-- `Q = ((t + 1)kq + 2)^{2(t + 1)k}`, the size bound of Lemma 4.1 with `d = (t + 1)k`. -/
def candSize (t k q : ℕ) : ℕ := ((t + 1) * k * q + 2) ^ (2 * ((t + 1) * k))

/-- The queries of one update of `Search(A)` (`s ≤ k`), plus those of a leaf, where `c` bounds
`|C₀|`. -/
def nodeQX (n t k lam q c : ℕ) : ℕ :=
  n * (2 * lam ^ k) + candSize t k q * (n * peelBound t k (candSize t k q)) +
    lam ^ k * (c + 1) ^ k * (t * n)

section Cost
variable {MM f q}
end Cost
variable {MM f}
end Matchoid
end


/-! ## The advertised statements

Notation: `MM` is a matchoid on the finite ground set `α`, given by matroids `M 0, …, M (l-1)`.
A finite set is feasible (`MM.Feasible`) if its trace on the ground set of every `M a` is
independent there. `MM.FreqLe' t` says that every element lies in the ground sets of at most `t`
of the matroids, so `MM` is a `t`-matchoid. `f` is the objective, given by a value oracle.

`MM.xalgorithm f q k λ` is the algorithm of Theorem 1.1 of the paper (defined above): it builds the
reserve set `C₀` (a `q`-candidate set computed by `Rep`), guesses `A ⊆ C₀`, runs the branching
search `Search(A)` with `λ` columns, and returns a set of maximum value among the examined sets
that are feasible and have size `k`. `MM.xalgorithmC f q k λ` is the same algorithm written as a
`Counted` program: every value query to `f` and every independence query to a matroid `M a`
costs one step, linear programs are counted separately (`lp`, with size `sz`), and all other
computation is free.
-/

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
  sorry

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
  sorry

end MainTheorem

end

end MatchoidFPT
