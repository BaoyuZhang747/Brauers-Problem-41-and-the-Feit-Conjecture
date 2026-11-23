import Feit.AbelianTwoLineOrbits
import Feit.TwoPrimeExtensionDegree

/-!
# Degree divisibility for extensions across an abelian 2-group quotient

The quotient is genuinely allowed to be noncyclic. The actual extension
torsor and coefficient cocycle give an affine 2-group orbit. Its cardinality
is a power of two bounded by the size of the full quotient-character group,
and hence divides the quotient order. The rational-base specialization is
the degree paragraph of abelian_two_detector.tex. No conductor or modular
detector assertion is bundled into this result.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.AbelianTwoExtensionDegree
open scoped IsMulCommutative

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    [IsMulCommutative (A ⧸ N)] (θ : Irr N) (X : CharacterExtensions N θ)

theorem relative_degree_dvd (K : IntermediateField ℚ ℂ)
    (hK : K ≤ cyclotomicClosure) (hθ : θ.field ≤ K)
    (hA : BrauerRealisationInput A) (hQ : IsPGroup 2 (A ⧸ N)) :
    K.relfinrank (K ⊔ X.val.field) ∣ Nat.card (A ⧸ N) := by
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hQ
  rw [ExtensionGaloisOrbitDegree.relative_degree_eq_orbit_card N θ K hK hθ hA X,
    TwoPrimeExtensionDegree.orbit_card_eq_return_range N θ X K hK hθ hA]
  exact AbelianTwoLineOrbits.card_range_dvd
    (IntermediateField.restrict hK).fixingSubgroup.subtype ha
    (CyclicNormExtensionReturns.returnLine N θ X K hK hθ hA)
    (CyclicNormExtensionReturns.returnLine_mul N θ X K hK hθ hA)

/-- The actual absolute character-field degree divides the abelian
2-group quotient order when the prescribed normal character is rational. -/
theorem finrank_dvd_of_rational (hrational : θ.field = ⊥)
    (hA : BrauerRealisationInput A) (hQ : IsPGroup 2 (A ⧸ N)) :
    Module.finrank ℚ X.val.field ∣ Nat.card (A ⧸ N) := by
  have hh := relative_degree_dvd N θ X ⊥ bot_le hrational.le hA hQ
  simpa only [bot_sup_eq, IntermediateField.relfinrank_bot_left] using hh

end Feit.AbelianTwoExtensionDegree
