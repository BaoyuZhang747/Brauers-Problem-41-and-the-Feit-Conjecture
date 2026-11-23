import Feit.CyclotomicQuotientData
import Feit.CyclotomicReturnQuotient
import Feit.CyclotomicMatchedConstructor
import Feit.WreathMatchedGeometry

/-!
# A full matched pair after an actual central quotient

All four clauses descend from the supplied matched pair. Perfectness proves
that the quotient centralizer is the image of the original one. The actual
ordinary characters and their fields, common scalar, and simultaneous matrix
returns are constructed by the checked quotient APIs. The ambient action is
its genuine conjugation image.
-/

noncomputable section
namespace Feit.CyclotomicMatchedQuotient

open CyclotomicQuotientData

variable {Ω : Type*} [Group Ω] [Finite Ω] {N H : Subgroup Ω} [N.Normal]
  {θ : OrdinaryIrreducibleCharacter N} {A : Subgroup (MulAut N)}
  (P : CyclotomicMatchedPairData N H θ A)
  [Group.IsPerfect N] (W : Subgroup Ω) [W.Normal]
  (hWN : W ≤ N) (hWH : W ≤ H)
  (hWC : W ≤ Subgroup.centralizer (N : Set Ω))
  (hR : W ≤ P.upper.ker) (hS : W.subgroupOf H ≤ P.lower.ker)

/-- The original common matrix return descends with the original two matrices. -/
def coefficientReturn
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure (alpha P W hS hWH).field σ) :
    CyclotomicCommonReturn (normalImage (N := N) W) (lowerImage (H := H) W)
      (upper P W hR) (lower P W hS) σ := by
  have hσ' : FixesFieldInCyclotomicClosure P.alpha.field σ := by
    simpa only [alpha_field] using hσ
  exact (P.coefficientReturn σ hσ').descendQuotient W hWN (by simpa using hR)
    (by rw [← MatchedQuotientGroups.quotient_imageMap_ker H W] at hS; exact hS)

/-- Actual full matched data on the quotient, requiring only its genuine
representation-kernel and central-quotient hypotheses. -/
def matchedPair :
    CyclotomicMatchedPairData (normalImage (N := N) W) (lowerImage (H := H) W)
      (theta P W hR) (conjugationImage (normalImage (N := N) W)) :=
  cyclotomicMatchedPairOfRepresentations _ _ (theta P W hR) (alpha P W hS hWH)
    (P.geometry.quotientOfCentralizingKernel W hWH hWC)
    (upper P W hR) (lower P W hS)
    (upper_affords P W hR) (lower_affords P W hS hWH)
    (scalarCharacter P W hR hWC)
    (upper_scalar P W hR hWC)
    (lower_scalar P W hR hS hWC
      (P.geometry.quotientOfCentralizingKernel W hWH hWC).centralizer_le)
    (fun σ hσ => ⟨coefficientReturn P W hWN hWH hR hS σ hσ⟩)

@[simp] theorem matchedPair_upper :
    (matchedPair P W hWN hWH hWC hR hS).upper = upper P W hR := rfl

@[simp] theorem matchedPair_lower :
    (matchedPair P W hWN hWH hWC hR hS).lower = lower P W hS := rfl

@[simp] theorem matchedPair_alpha_field :
    (matchedPair P W hWN hWH hWC hR hS).alpha.field = P.alpha.field :=
  alpha_field P W hS hWH

include P hWH hWC in
/-- The proper lower-intersection index is unchanged by this quotient. -/
theorem lower_index :
    (normalImage (N := N) W ⊓ lowerImage (H := H) W).relIndex
      (normalImage (N := N) W) = (N ⊓ H).relIndex N :=
  P.geometry.quotient_lower_index W hWH hWC

end Feit.CyclotomicMatchedQuotient
