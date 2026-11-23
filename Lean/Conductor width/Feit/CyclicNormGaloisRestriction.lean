import Feit.CyclotomicClosureRootExclusion
import Feit.CyclotomicMatchedPairs

/-! Actual restriction from closure automorphisms fixing K to a normal
finite ambient E. Surjectivity uses individual extensions, with no
homomorphic choice of lifts. Its kernel is exactly the automorphisms
fixing E, as needed by the cyclic norm matching argument. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclicNormGaloisRestriction

variable (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hK : K ≤ E) (hE : E ≤ cyclotomicClosure)

private def ambientRestriction : (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) →* (E ≃ₐ[ℚ] E) := by
  letI : Algebra E cyclotomicClosure := (IntermediateField.inclusion hE).toAlgebra
  letI : IsScalarTower ℚ E cyclotomicClosure := IsScalarTower.of_algHom (IntermediateField.inclusion hE)
  exact AlgEquiv.restrictNormalHom E

private theorem ambientRestriction_commutes
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (x : E) :
    IntermediateField.inclusion hE (ambientRestriction E hE σ x) =
      σ (IntermediateField.inclusion hE x) := by
  let : Algebra E cyclotomicClosure := (IntermediateField.inclusion hE).toAlgebra
  let : IsScalarTower ℚ E cyclotomicClosure := IsScalarTower.of_algHom (IntermediateField.inclusion hE)
  exact AlgEquiv.restrictNormal_commutes σ E x

/-- The literal relative restriction homomorphism. -/
def restriction : (IntermediateField.restrict (hK.trans hE)).fixingSubgroup →*
    (IntermediateField.restrict hK).fixingSubgroup where
  toFun σ := ⟨ambientRestriction E hE σ.val, by
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    apply (IntermediateField.inclusion hE).injective
    refine (ambientRestriction_commutes E hE σ.val x).trans ?_
    apply (IntermediateField.mem_fixingSubgroup_iff _ σ.val).mp σ.property
    exact (IntermediateField.mem_restrict (hK.trans hE) _).mpr
      ((IntermediateField.mem_restrict hK x).mp hx)⟩
  map_one' := Subtype.ext (map_one (ambientRestriction E hE))
  map_mul' σ τ := Subtype.ext (map_mul (ambientRestriction E hE) σ.val τ.val)

theorem restriction_commutes
    (σ : (IntermediateField.restrict (hK.trans hE)).fixingSubgroup) (x : E) :
    IntermediateField.inclusion hE ((restriction K E hK hE σ).val x) =
      σ.val (IntermediateField.inclusion hE x) :=
  ambientRestriction_commutes E hE σ.val x

/-- Every actual relative automorphism has a closure lift still fixing K. -/
theorem restriction_surjective : Function.Surjective (restriction K E hK hE) := by
  intro σ
  obtain ⟨τ, hτ⟩ := exists_cyclotomicClosure_automorphism_extension hE σ.val
  have hfix : τ ∈ (IntermediateField.restrict (hK.trans hE)).fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff _ τ).mpr
    intro x hx
    have hxK : (x : ℂ) ∈ K := (IntermediateField.mem_restrict _ x).mp hx
    let y : E := ⟨x, hK hxK⟩
    have hy : σ.val y = y := (IntermediateField.mem_fixingSubgroup_iff _ σ.val).mp
      σ.property y ((IntermediateField.mem_restrict hK y).mpr hxK)
    exact (hτ y).trans (congrArg (IntermediateField.inclusion hE) hy)
  refine ⟨⟨τ, hfix⟩, ?_⟩
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  apply (IntermediateField.inclusion hE).injective
  exact (restriction_commutes K E hK hE ⟨τ, hfix⟩ x).trans (hτ x)

/-- The restriction kernel is literal fixedness on E. -/
theorem restriction_eq_one_iff
    (σ : (IntermediateField.restrict (hK.trans hE)).fixingSubgroup) :
    restriction K E hK hE σ = 1 ↔ FixesFieldInCyclotomicClosure E σ.val := by
  constructor
  · intro h x hx
    let y : E := ⟨x, hx⟩
    have he := restriction_commutes K E hK hE σ y
    rw [h] at he
    exact he.symm
  · intro h
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    apply (IntermediateField.inclusion hE).injective
    exact (restriction_commutes K E hK hE σ x).trans (h _ x.property)

end Feit.CyclicNormGaloisRestriction
