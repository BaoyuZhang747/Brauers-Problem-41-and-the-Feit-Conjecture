import Feit.SourceAllocationAverage

/-! Literal subset and permutation coordinates for `cla:allocation-average`. -/
noncomputable section
namespace Feit.EnumeratedBlockAllocations
open scoped Pointwise BigOperators

variable {J : Type*} (n : J → ℕ)
abbrev Points := Σ j, Fin (n j)

/-- The product of block symmetric groups as permutations of the literal disjoint union. -/
def pointWeyl : Weyl n →* Equiv.Perm (Points n) where
  toFun w := Equiv.sigmaCongrRight w
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem pointWeyl_apply (w : Weyl n) (j : J) (x : Fin (n j)) :
    pointWeyl n w ⟨j,x⟩ = ⟨j,w j x⟩ := rfl

theorem pointWeyl_injective : Function.Injective (pointWeyl n) := by
  intro v w h
  funext j
  apply Equiv.ext
  intro x
  have hh := congrArg (fun u : Equiv.Perm (Points n) => u ⟨j,x⟩) h
  exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2

variable (s : Equiv.Perm J) (hn : ∀ j, n (s j) = n j)

/-- The actual source permutation sending the ith entry to the ith entry. -/
def pointFrobenius : Equiv.Perm (Points n) := Equiv.sigmaCongr s (blockEquiv n s hn)

@[simp] theorem pointFrobenius_apply (j : J) (x : Fin (n j)) :
    pointFrobenius n s hn ⟨j,x⟩ = ⟨s j,blockEquiv n s hn j x⟩ := rfl

/-- The automorphism denoted `F(y)` in the source is literal permutation conjugation. -/
theorem pointFrobenius_conjugation (w : Weyl n) :
    (pointFrobenius n s hn).permCongr (pointWeyl n w) =
      pointWeyl n (frobeniusAut n s hn w) := by
  apply Equiv.ext
  intro z
  obtain ⟨⟨j,x⟩, rfl⟩ := (pointFrobenius n s hn).surjective z
  change pointFrobenius n s hn (pointWeyl n w
      ((pointFrobenius n s hn).symm (pointFrobenius n s hn ⟨j,x⟩))) =
    pointWeyl n (frobeniusAut n s hn w) (pointFrobenius n s hn ⟨j,x⟩)
  rw [Equiv.symm_apply_apply]
  change (⟨s j, blockEquiv n s hn j (w j x)⟩ : Points n) =
    (⟨s j, frobeniusAut n s hn w (s j) (blockEquiv n s hn j x)⟩ : Points n)
  rw [frobeniusAut_apply]
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]

variable [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
@[simp] theorem mem_literalSubset (T : Subsets n) (j : J) (x : Fin (n j)) :
    Sigma.mk j x ∈ literalSubset n T ↔ x ∈ T j := by simp [literalSubset]

theorem literalSubset_smul (w : Weyl n) (T : Subsets n) :
    literalSubset n (w • T) = pointWeyl n w • literalSubset n T := by
  ext z
  obtain ⟨⟨j,x⟩, rfl⟩ := (pointWeyl n w).surjective z
  change Sigma.mk j (w j x) ∈ literalSubset n (w • T) ↔
    pointWeyl n w • Sigma.mk j x ∈ pointWeyl n w • literalSubset n T
  rw [Finset.smul_mem_smul_finset_iff, mem_literalSubset, mem_literalSubset]
  exact Finset.smul_mem_smul_finset_iff (w j)

theorem literalSubset_frobenius (T : Subsets n) :
    literalSubset n (frobenius n s hn T) =
      pointFrobenius n s hn • literalSubset n T := by
  ext z
  obtain ⟨⟨j,x⟩, rfl⟩ := (pointFrobenius n s hn).surjective z
  change Sigma.mk (s j) (blockEquiv n s hn j x) ∈ literalSubset n (frobenius n s hn T) ↔
    pointFrobenius n s hn • Sigma.mk j x ∈ pointFrobenius n s hn • literalSubset n T
  rw [Finset.smul_mem_smul_finset_iff, mem_literalSubset, mem_literalSubset, frobenius_apply]
  simp

/-- Equality of the source incidence predicate and the proved block-coordinate predicate. -/
theorem literal_incidence_iff (w : Weyl n) (T : Subsets n) :
    pointWeyl n w • (pointFrobenius n s hn • literalSubset n T) = literalSubset n T ↔
      w • frobenius n s hn T = T := by
  rw [← literalSubset_frobenius, ← literalSubset_smul]
  exact (literalSubsetEquiv n).injective.eq_iff

end Feit.EnumeratedBlockAllocations
