module

public import Mathlib
public import MatchoidFPT.Defs

@[expose] public section

namespace MatchoidFPT

namespace Matchoid

variable {α : Type*} {l : ℕ} (MM : Matchoid α l)

/-- Every element lies in the ground sets of at most `t` matroids. -/
def FreqLe (t : ℕ) : Prop := ∀ x : α, {a : Fin l | x ∈ (MM.M a).E}.ncard ≤ t

/-- Feasible sets of a matchoid are closed under taking subsets. -/
theorem Indep.subset {MM : Matchoid α l} {S T : Set α} (hS : MM.Indep S) (hTS : T ⊆ S) :
    MM.Indep T := fun a =>
  (hS a).subset (Set.inter_subset_inter_left _ hTS)

end Matchoid

end MatchoidFPT
