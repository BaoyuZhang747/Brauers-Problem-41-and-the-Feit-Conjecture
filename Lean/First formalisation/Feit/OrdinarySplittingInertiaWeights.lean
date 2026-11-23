import Feit.OrdinaryInertiaWeights
import Feit.SplittingInertiaTwistWeights

/-! An actual ordinary character return and actual prime inertia membership
give invariance of the genuine splitting-residue reduction weights. All
coefficient automorphisms, the integral unit line and semilinear return are
constructed. The published lattice input is applied over the actual residue
field, and exact scalar-extension devissage supplies the passage to E. -/

noncomputable section
namespace Feit.FiniteCyclotomicRealisation

open NumberField NumberFieldModularSystem

variable {G : Type} [Group G] [Finite G] {X : Irr G}
  (R : FiniteCyclotomicRealisation X.realization)
  (P : Ideal (𝓞 R.field)) [P.IsPrime]
  {ℓ : ℕ} [P.LiesOver (Ideal.span {(ℓ : ℤ)})]
  (E : Type) [Field E] [Algebra (residueField R.field P) E]

/-- Actual ordinary inertia returns preserve weights over any extension of
the genuine residue field, in particular its algebraic closure. -/
theorem splittingCompositionWeight_of_ordinary_inertia_return
    (hℓ : ℓ.Prime) (h : BrauerRealisationInput G)
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P hℓ))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ν : G →* ℂˣ)
    (hreturn : Irr.galoisConjugate h σ X = X.twist ν)
    (hσ : R.coefficientRestriction σ ∈ P.inertia (R.field ≃ₐ[ℚ] R.field))
    (c : SimpleRepresentationClasses.Class E G) :
    SimpleRepresentationClasses.compositionWeight
        (L.splittingReduction (residueField R.field P) E)
      (SimpleRepresentationClasses.twist
        (StableIntegralLattice.extendedResidueLine
          (k := residueField R.field P) (E := E)
          (IntegralFiniteLine.localLine P (R.fieldLine ν))) c) =
      SimpleRepresentationClasses.compositionWeight
        (L.splittingReduction (residueField R.field P) E) c := by
  let δ : P.inertia (R.field ≃ₐ[ℚ] R.field) := ⟨R.coefficientRestriction σ, hσ⟩
  let d := inertiaToDecomposition ℚ R.field P δ
  obtain ⟨e, he⟩ := R.exists_integral_semilinear_return h σ ν hreturn P
  exact L.splittingCompositionWeight_inertia_return (systemOfLiesOver R.field P hℓ) hL
    (IntegralFiniteLine.localLine P (R.fieldLine ν)) (localAut ℚ R.field P d)
    (R.coefficientRestriction σ).toRingEquiv
    (fraction_compatible ℚ R.field P d)
    (fun r => (inertia_residue_compatible ℚ R.field P
      (prime_ne_bot R.field P hℓ) δ r).symm) e he c

end Feit.FiniteCyclotomicRealisation
