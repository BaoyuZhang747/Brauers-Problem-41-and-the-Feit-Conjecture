import Feit.CyclotomicWreathMatchedData
import Feit.CyclotomicMatchedConstructor

/-! # The constructed matched pair on the full symmetric wreath product -/

noncomputable section
namespace Feit.CyclotomicWreathMatchedPair
open PermutationWreathProduct

variable {Ω : Type*} [Group Ω] [Finite Ω] {N H : Subgroup Ω} [N.Normal]
  {θ : OrdinaryIrreducibleCharacter N} {A : Subgroup (MulAut N)}
  (P : CyclotomicMatchedPairData N H θ A) (n : ℕ)

local instance wreathMatchedPairNormal : (normalSubgroup (N := N) n).Normal :=
  baseSubgroup_normal (permutationAction n) N
/-- The complete matched pair on the full symmetric wreath product. Every
representation and compatibility clause is constructed from the given pair. -/
def matchedPair (hn : 0 < n) :
    CyclotomicMatchedPairData (normalSubgroup (N := N) n) (lowerSubgroup (H := H) n)
      (theta (θ := θ) n) (conjugationImage (normalSubgroup (N := N) n)) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact cyclotomicMatchedPairOfRepresentations
    (normalSubgroup (N := N) n) (lowerSubgroup (H := H) n) (theta (θ := θ) n) (alpha P n)
    (matchedGeometry (permutationAction n) N H P.geometry) (upper P n) (lower P n)
    (upper_affords P n) (lower_affords P n) (scalarCharacter P n)
    (upper_scalar P n) (lower_scalar P n) (coefficient_returns P n hn)

theorem matchedPair_alpha_field (hn : 0 < n) : (matchedPair P n hn).alpha.field = P.alpha.field :=
  alpha_field P n hn

end Feit.CyclotomicWreathMatchedPair
