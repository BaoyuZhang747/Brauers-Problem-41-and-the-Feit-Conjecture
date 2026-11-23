import Feit.MarkedUnitarySpecialProjectionR6
import Feit.MarkedUnitaryLeviDeterminantR6
import Feit.QuadraticUnitRatioR6

/-! Every norm-one determinant occurs in the literal paired outside Levi.
Consequently the actual hyperbolic unitary group is the product of its
determinant-one subgroup with this Levi, and with the same flag parabolic.
The construction uses a single outside coordinate and permits middle rank zero. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryDeterminantSurjectionR6
open Matrix MarkedUnitaryHyperbolicFormR6 MarkedUnitaryLeviFactorsR6
open MarkedUnitaryDeterminantR6 MarkedUnitarySpecialProjectionR6
open CenteredUnitaryScalarCentralizerR3 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3 QuadraticFiniteFieldTraceOneR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

theorem leviDet_surjective (hl : 0<l) : Function.Surjective (leviDet F K hquad l v) := by
  intro x
  obtain ⟨a,ha⟩ := QuadraticUnitRatioR6.exists_unit_ratio F K hquad x
  let A := StandardUnitaryDeterminantQuotientR3.diagonalUnit K l ⟨0,hl⟩ a
  refine ⟨inverseHom F K hquad l v (A,1),?_⟩
  apply Subtype.ext
  apply Units.ext
  rw [leviDet_value,MarkedUnitaryLeviDeterminantR6.inverseHom_matrix_det]
  have hA : A.val.det=(a:K) := by
    simp [A,StandardUnitaryDeterminantQuotientR3.diagonalUnit]
  rw [hA]
  simpa only [OneMemClass.coe_one,Units.val_one,Matrix.det_one,mul_one] using ha

def quotientEquiv (hl : 0<l) : unitaryLevi F K hquad l v ⧸ leviSpecial F K hquad l v ≃*
    normOneUnits F K hquad :=
  (QuotientGroup.quotientMulEquivOfEq (leviDet_ker F K hquad l v).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (leviDet F K hquad l v)
      (leviDet_surjective F K hquad l v hl))

theorem quotientEquiv_mk (hl : 0<l) (g : unitaryLevi F K hquad l v) :
    quotientEquiv F K hquad l v hl (QuotientGroup.mk' (leviSpecial F K hquad l v) g)=
      leviDet F K hquad l v g := rfl

theorem quotient_isCyclic (hl : 0<l) :
    IsCyclic (unitaryLevi F K hquad l v ⧸ leviSpecial F K hquad l v) := by
  let : Finite K := finite_extension F K hquad
  exact isCyclic_of_injective (quotientEquiv F K hquad l v hl).toMonoidHom
    (quotientEquiv F K hquad l v hl).injective

theorem leviSpecial_index (hl : 0<l) :
    (leviSpecial F K hquad l v).index=Nat.card F+1 := by
  change Nat.card (unitaryLevi F K hquad l v ⧸ leviSpecial F K hquad l v)=_
  rw [Nat.card_congr (quotientEquiv F K hquad l v hl).toEquiv,
    FiniteFieldPowerIndexR3.normOneUnits_card]

theorem exists_special_levi (hl : 0<l) (g : hyperbolicGU F K hquad l v) :
    ∃ s : special F K hquad l v, ∃ t : unitaryLevi F K hquad l v,
      g=s.val*MarkedUnitaryDeterminantR6.leviInclusion F K hquad l v t := by
  obtain ⟨t,ht⟩ := leviDet_surjective F K hquad l v hl (ambientDet F K hquad l v g)
  have hs : g*(MarkedUnitaryDeterminantR6.leviInclusion F K hquad l v t)⁻¹ ∈
      special F K hquad l v := by
    change ambientDet F K hquad l v (g*(MarkedUnitaryDeterminantR6.leviInclusion F K hquad l v t)⁻¹)=1
    rw [map_mul,map_inv]
    change ambientDet F K hquad l v g*(leviDet F K hquad l v t)⁻¹=1
    rw [ht,mul_inv_cancel]
  exact ⟨⟨_,hs⟩,t,(inv_mul_cancel_right _ _).symm⟩

theorem exists_special_parabolic (hl : 0<l) (g : hyperbolicGU F K hquad l v) :
    ∃ s : special F K hquad l v, ∃ t : MarkedUnitaryFlagR6.parabolic F K hquad l v,
      g=s.val*parabolicInclusion F K hquad l v t := by
  obtain ⟨s,t,he⟩ := exists_special_levi F K hquad l v hl g
  exact ⟨s,MarkedUnitaryParabolicProjectionR6.leviInclusion F K hquad l v t,he⟩

def standardLeviInclusion : unitaryLevi F K hquad l v →* standardGU F K hquad (2*l+v) :=
  (standardEquiv F K hquad l v).toMonoidHom.comp (MarkedUnitaryDeterminantR6.leviInclusion F K hquad l v)

def standardParabolicInclusion : MarkedUnitaryFlagR6.parabolic F K hquad l v →*
    standardGU F K hquad (2*l+v) :=
  (standardEquiv F K hquad l v).toMonoidHom.comp (parabolicInclusion F K hquad l v)

theorem exists_standardSU_levi (hl : 0<l) (g : standardGU F K hquad (2*l+v)) :
    ∃ s : standardSU F K hquad (2*l+v), ∃ t : unitaryLevi F K hquad l v,
      g=toGU F K hquad (2*l+v) s*standardLeviInclusion F K hquad l v t := by
  obtain ⟨s,t,he⟩ := exists_special_levi F K hquad l v hl ((standardEquiv F K hquad l v).symm g)
  refine ⟨toStandardSpecial F K hquad l v s,t,?_⟩
  have h := congrArg (standardEquiv F K hquad l v) he
  simpa only [MulEquiv.apply_symm_apply,map_mul,toStandardSpecial_toGU,
    standardLeviInclusion,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom] using h

theorem exists_standardSU_parabolic (hl : 0<l) (g : standardGU F K hquad (2*l+v)) :
    ∃ s : standardSU F K hquad (2*l+v), ∃ t : MarkedUnitaryFlagR6.parabolic F K hquad l v,
      g=toGU F K hquad (2*l+v) s*standardParabolicInclusion F K hquad l v t := by
  obtain ⟨s,t,he⟩ := exists_standardSU_levi F K hquad l v hl g
  exact ⟨s,MarkedUnitaryParabolicProjectionR6.leviInclusion F K hquad l v t,he⟩

end Feit.MarkedUnitaryDeterminantSurjectionR6
