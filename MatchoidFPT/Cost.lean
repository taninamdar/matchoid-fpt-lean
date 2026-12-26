module

public import Mathlib
public import MatchoidFPT.Defs

@[expose] public section

namespace MatchoidFPT

/-!
# The cost model

A computation `Counted β` returns a value of type `β` together with a `Tally`:
* `q`: the number of oracle queries (value queries to `f` and independence queries to the
  matroids), each costing one step;
* `lp`: the number of linear programs solved;
* `sz`: the largest size (number of variables plus number of constraints) of a linear
  program solved.

All other computation is free in this model. The primitives that cost something are
`Counted.tick` (one oracle query) and `Counted.lp` (one linear program); the oracle
primitives themselves are defined where the oracles are (`Matchoid.indQ`, `valQ`).
-/

open Finset

namespace Tally

@[simp] lemma zero_q : (0 : Tally).q = 0 := rfl
@[simp] lemma zero_lp : (0 : Tally).lp = 0 := rfl
@[simp] lemma zero_sz : (0 : Tally).sz = 0 := rfl
@[simp] lemma add_q (x y : Tally) : (x + y).q = x.q + y.q := rfl
@[simp] lemma add_lp (x y : Tally) : (x + y).lp = x.lp + y.lp := rfl
@[simp] lemma add_sz (x y : Tally) : (x + y).sz = max x.sz y.sz := rfl

instance : AddCommMonoid Tally where
  add_assoc x y z := by ext <;> simp [Nat.add_assoc, max_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp [Nat.add_comm, max_comm]
  nsmul := nsmulRec

/-- `x` is within the budget `(Q, P, S)`. -/
def Le (x : Tally) (Q P S : ℕ) : Prop := x.q ≤ Q ∧ x.lp ≤ P ∧ x.sz ≤ S

lemma sum_q {ι : Type*} (s : Finset ι) (f : ι → Tally) : (∑ i ∈ s, f i).q = ∑ i ∈ s, (f i).q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_q, ih]

lemma sum_lp {ι : Type*} (s : Finset ι) (f : ι → Tally) :
    (∑ i ∈ s, f i).lp = ∑ i ∈ s, (f i).lp := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_lp, ih]

lemma sum_sz_le {ι : Type*} (s : Finset ι) (f : ι → Tally) (S : ℕ) (h : ∀ i ∈ s, (f i).sz ≤ S) :
    (∑ i ∈ s, f i).sz ≤ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, add_sz]
    exact max_le (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma list_sum_q (L : List Tally) : L.sum.q = (L.map Tally.q).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [ih]

end Tally

namespace Counted

variable {β γ : Type*}

/-- **The linear-programming primitive.** Decide whether some probability vector `p` on the
finite set `cols` gives every row `c ∈ rows` weight more than `θ` on the columns `i` with
`A c i`. The cost is one linear program with `|cols| + |rows|` variables and constraints. -/
def lp {ι ρ : Type*} (cols : Finset ι) (rows : Finset ρ) (A : ρ → ι → Bool) (θ : ℝ) :
    Counted Prop :=
  ⟨∃ p : ι → ℝ, (∀ i ∈ cols, 0 ≤ p i) ∧ ∑ i ∈ cols, p i = 1 ∧
    ∀ c ∈ rows, θ < ∑ i ∈ cols.filter (fun i => A c i = true), p i,
   ⟨0, 1, cols.card + rows.card⟩⟩

/-- Run a computation for every element of a list, threading a state. -/
def foldl (g : γ → β → Counted γ) : γ → List β → Counted γ
  | c, [] => ret c
  | c, x :: L => (g c x).bind fun c' => foldl g c' L

lemma filterL_val (P : β → Counted Bool) :
    ∀ L : List β, (filterL P L).val = L.filter fun x => (P x).val
  | [] => rfl
  | x :: L => by
    simp only [filterL, bind_val, ret_val, filterL_val P L, List.filter_cons]

lemma filterL_cost (P : β → Counted Bool) :
    ∀ L : List β, (filterL P L).cost = (L.map fun x => (P x).cost).sum
  | [] => rfl
  | x :: L => by
    simp only [filterL, bind_cost, ret_cost, add_zero, filterL_cost P L, List.map_cons,
      List.sum_cons]

lemma filter_val [DecidableEq β] (s : Finset β) (P : β → Counted Bool) :
    (filter s P).val = s.filter fun x => (P x).val := by
  ext x
  simp [filter, filterL_val]

lemma filter_cost [DecidableEq β] (s : Finset β) (P : β → Counted Bool) :
    (filter s P).cost = ∑ x ∈ s, (P x).cost := by
  simp only [filter, bind_cost, ret_cost, add_zero, filterL_cost]
  exact Finset.sum_map_toList _ _

end Counted

end MatchoidFPT
