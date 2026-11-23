import Feit.FiniteCyclotomicLines
import Feit.CoefficientSemilinearReturn
import Feit.IrrGaloisActions

/-! A prescribed ordinary-character return gives an actual semilinear
intertwiner on its fixed finite cyclotomic realization and an integral unit
line. Restriction of the closure automorphism is constructed on that normal
finite field. No matrix return, line integrality or compatible restriction
equation is supplied as an extra hypothesis. -/

noncomputable section
namespace Feit.FiniteCyclotomicRealisation

private theorem inclusion_eq_of_value_eq {K L : IntermediateField ℚ ℂ}
    (h : K ≤ L) (x : K) (y : L) (he : (x : ℂ) = (y : ℂ)) :
    IntermediateField.inclusion h x = y := Subtype.ext he

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {G : Type*} [Group G] [Finite G] {X : Irr G}
  (R : FiniteCyclotomicRealisation X.realization)

def coefficientRestriction :
    (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) →* (R.field ≃ₐ[ℚ] R.field) := by
  let : Algebra R.field cyclotomicClosure :=
    (IntermediateField.inclusion R.field_le_closure).toAlgebra
  let : IsScalarTower ℚ R.field cyclotomicClosure :=
    IsScalarTower.of_algHom (IntermediateField.inclusion R.field_le_closure)
  exact AlgEquiv.restrictNormalHom R.field

omit [Finite G] in
theorem coefficientRestriction_commutes
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (x : R.field) :
    IntermediateField.inclusion R.field_le_closure (R.coefficientRestriction σ x) =
      σ (IntermediateField.inclusion R.field_le_closure x) := by
  let : Algebra R.field cyclotomicClosure :=
    (IntermediateField.inclusion R.field_le_closure).toAlgebra
  let : IsScalarTower ℚ R.field cyclotomicClosure :=
    IsScalarTower.of_algHom (IntermediateField.inclusion R.field_le_closure)
  exact AlgEquiv.restrictNormal_commutes σ R.field x

theorem closure_trace (g : G) :
    IntermediateField.inclusion R.field_le_closure (R.representation.character g) =
      X.closureValue g :=
  inclusion_eq_of_value_eq R.field_le_closure (R.representation.character g) (X.closureValue g)
    ((R.affords g).trans
      ((congrFun X.realization_character g).trans (Irr.closureValue_coe X g).symm))

theorem finite_trace_return (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ν : G →* ℂˣ)
    (hreturn : Irr.galoisConjugate h σ X = X.twist ν) (g : G) :
    R.coefficientRestriction σ (R.representation.character g) =
      (R.fieldLine ν g : R.field) * R.representation.character g := by
  apply Subtype.ext
  have hr := congrArg (fun Y : Irr G => Y g) hreturn
  simp only [Irr.galoisConjugate_apply, Irr.twist_apply] at hr
  have hc := congrArg (fun z : cyclotomicClosure => (z : ℂ))
    (R.coefficientRestriction_commutes σ (R.representation.character g))
  rw [R.closure_trace] at hc
  exact hc.trans (hr.trans (by
    rw [IntermediateField.coe_mul, fieldLine_coe, R.affords, X.realization_character]))

/-- The original finite realization, with the actual prime-local unit line,
admits the required fraction-field semilinear return. -/
theorem exists_integral_semilinear_return (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ν : G →* ℂˣ)
    (hreturn : Irr.galoisConjugate h σ X = X.twist ν)
    (P : Ideal (NumberField.RingOfIntegers R.field)) [P.IsPrime] :
    ∃ e : (Fin X.realization.degree → R.field) ≃ₛₗ[
        RingHomClass.toRingHom (R.coefficientRestriction σ).toRingEquiv]
        (Fin X.realization.degree → R.field),
      ∀ g x, e (R.representation g x) =
        algebraMap (NumberFieldModularSystem.localRing R.field P) R.field
          (IntegralFiniteLine.localLine P (R.fieldLine ν) g :
            NumberFieldModularSystem.localRing R.field P) • R.representation g (e x) := by
  let : Representation.IsIrreducible X.realization.representation := X.realization.irreducible
  let : Representation.IsIrreducible
      (coordinateScalarExtension R.field.subtype R.representation) := by
    apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
    let E := LinearEquiv.ofBijective
      (Representation.IntertwiningMap.equivLinearMapAsModule X.realization.representation
        (coordinateScalarExtension R.field.subtype R.representation)
        R.equivalence.toIntertwiningMap) R.equivalence.bijective
    exact IsSimpleModule.congr E.symm
  obtain ⟨e, he⟩ := exists_semilinear_return_of_trace R.field.subtype R.representation
    (R.coefficientRestriction σ).toRingEquiv (R.fieldLine ν) (R.finite_trace_return h σ ν hreturn)
  exact ⟨e, fun g x => by simpa only [IntegralFiniteLine.localLine_fraction] using he g x⟩

end Feit.FiniteCyclotomicRealisation
