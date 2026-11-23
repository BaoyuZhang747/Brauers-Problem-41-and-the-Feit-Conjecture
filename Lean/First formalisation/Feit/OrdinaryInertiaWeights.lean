import Feit.OrdinaryIntegralReturn
import Feit.NumberFieldPrimeResidue
import Feit.IntegralInertiaTwistWeights

/-! Actual ordinary coefficient returns imply invariance of reduction weights.
The prime-local coefficient maps, integral line and semilinear intertwiner are
all constructed from the given ordinary return and actual inertia membership.
Only the reviewed lattice-independence theorem is an additional background
input. This statement works over the actual finite residue field. -/

noncomputable section
namespace Feit.FiniteCyclotomicRealisation

open NumberField NumberFieldModularSystem

variable {G : Type} [Group G] [Finite G] {X : Irr G}
  (R : FiniteCyclotomicRealisation X.realization)
  (P : Ideal (𝓞 R.field)) [P.IsPrime]
  {ℓ : ℕ} [P.LiesOver (Ideal.span {(ℓ : ℤ)})]

theorem compositionWeight_of_ordinary_inertia_return
    (hℓ : ℓ.Prime) (h : BrauerRealisationInput G)
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P hℓ))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ν : G →* ℂˣ)
    (hreturn : Irr.galoisConjugate h σ X = X.twist ν)
    (hσ : R.coefficientRestriction σ ∈ P.inertia (R.field ≃ₐ[ℚ] R.field))
    (c : SimpleRepresentationClasses.Class (residueField R.field P) G) :
    SimpleRepresentationClasses.compositionWeight (L.reduction (residueField R.field P))
      (SimpleRepresentationClasses.twist
        (IntegralReduction.mapUnitLine (IntegralFiniteLine.localLine P (R.fieldLine ν))) c) =
      SimpleRepresentationClasses.compositionWeight
        (L.reduction (residueField R.field P)) c := by
  let δ : P.inertia (R.field ≃ₐ[ℚ] R.field) := ⟨R.coefficientRestriction σ, hσ⟩
  let d := inertiaToDecomposition ℚ R.field P δ
  obtain ⟨e, he⟩ := R.exists_integral_semilinear_return h σ ν hreturn P
  exact L.compositionWeight_inertia_return (systemOfLiesOver R.field P hℓ) hL
    (IntegralFiniteLine.localLine P (R.fieldLine ν)) (localAut ℚ R.field P d)
    (R.coefficientRestriction σ).toRingEquiv
    (fraction_compatible ℚ R.field P d)
    (fun r => (inertia_residue_compatible ℚ R.field P
      (prime_ne_bot R.field P hℓ) δ r).symm) e he c

end Feit.FiniteCyclotomicRealisation
