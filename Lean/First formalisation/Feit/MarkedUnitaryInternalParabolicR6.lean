import Feit.MarkedUnitaryDeterminantSurjectionR6
import Feit.MarkedUnitarySpecialKernelR6
import Feit.MarkedUnitaryPCoreR6

/-! The same marked parabolic as a subgroup of the actual hyperbolic GU,
with its exact projection and determinant-one intersection. These coordinate
maps feed induction from an actual subgroup of GU. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryInternalParabolicR6
open MarkedUnitaryHyperbolicFormR6 MarkedUnitaryLeviFactorsR6
open MarkedUnitaryDeterminantR6 MarkedUnitarySpecialProjectionR6
open CenteredUnitaryScalarCentralizerR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

def parabolic : Subgroup (hyperbolicGU F K hquad l v) :=
  (MarkedUnitaryFlagR6.parabolic F K hquad l v).subgroupOf (hyperbolicGU F K hquad l v)

def parabolicEquiv : parabolic F K hquad l v ≃* MarkedUnitaryFlagR6.parabolic F K hquad l v :=
  Subgroup.subgroupOfEquivOfLe inf_le_right

theorem parabolicEquiv_value (g : parabolic F K hquad l v) :
    (parabolicEquiv F K hquad l v g).val=g.val.val := rfl

def projection : parabolic F K hquad l v →* unitaryLevi F K hquad l v :=
  (MarkedUnitaryParabolicProjectionR6.leviProjection F K hquad l v).comp
    (parabolicEquiv F K hquad l v).toMonoidHom

theorem projection_surjective : Function.Surjective (projection F K hquad l v) :=
  (MarkedUnitaryParabolicProjectionR6.leviProjection_surjective F K hquad l v).comp
    (parabolicEquiv F K hquad l v).surjective

instance special_normal : (special F K hquad l v).Normal := by
  unfold special
  infer_instance

def lowerEquiv : (special F K hquad l v).subgroupOf (parabolic F K hquad l v) ≃*
    parabolicSpecial F K hquad l v where
  toFun g := ⟨parabolicEquiv F K hquad l v g.val,g.property⟩
  invFun g := ⟨(parabolicEquiv F K hquad l v).symm g.val,g.property⟩
  left_inv g := rfl
  right_inv g := rfl
  map_mul' g h := rfl

def lowerProjection : (special F K hquad l v).subgroupOf (parabolic F K hquad l v) →*
    leviSpecial F K hquad l v :=
  (specialProjection F K hquad l v).comp (lowerEquiv F K hquad l v).toMonoidHom

theorem lowerProjection_surjective : Function.Surjective (lowerProjection F K hquad l v) :=
  (specialProjection_surjective F K hquad l v).comp (lowerEquiv F K hquad l v).surjective

theorem lowerProjection_square
    (g : (special F K hquad l v).subgroupOf (parabolic F K hquad l v)) :
    (lowerProjection F K hquad l v g).val=projection F K hquad l v g.val := rfl

theorem lowerProjection_kernel : (lowerProjection F K hquad l v).ker=
    ((MarkedUnitaryParabolicProjectionR6.radicalInParabolic F K hquad l v).comap
      (parabolicSpecial F K hquad l v).subtype).comap (lowerEquiv F K hquad l v).toMonoidHom := by
  rw [← MarkedUnitaryPCoreR6.specialProjection_ker]
  rfl

theorem cover (hl : 0<l) (g : hyperbolicGU F K hquad l v) :
    ∃ s : special F K hquad l v, ∃ p : parabolic F K hquad l v, g=s.val*p.val := by
  obtain ⟨s,p,hg⟩ := MarkedUnitaryDeterminantSurjectionR6.exists_special_parabolic F K hquad l v hl g
  exact ⟨s,(parabolicEquiv F K hquad l v).symm p,hg⟩

theorem ambientDet_surjective (hl : 0<l) : Function.Surjective (ambientDet F K hquad l v) := by
  intro x
  obtain ⟨t,ht⟩ := MarkedUnitaryDeterminantSurjectionR6.leviDet_surjective F K hquad l v hl x
  exact ⟨MarkedUnitaryDeterminantR6.leviInclusion F K hquad l v t,ht⟩

def ambientQuotientEquiv (hl : 0<l) : hyperbolicGU F K hquad l v ⧸ special F K hquad l v ≃*
    normOneUnits F K hquad :=
  QuotientGroup.quotientKerEquivOfSurjective (ambientDet F K hquad l v)
    (ambientDet_surjective F K hquad l v hl)

theorem ambient_quotient_isCyclic (hl : 0<l) :
    IsCyclic (hyperbolicGU F K hquad l v ⧸ special F K hquad l v) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact isCyclic_of_injective (ambientQuotientEquiv F K hquad l v hl).toMonoidHom
    (ambientQuotientEquiv F K hquad l v hl).injective

def determinant : parabolic F K hquad l v →* normOneUnits F K hquad :=
  (ambientDet F K hquad l v).comp (parabolic F K hquad l v).subtype

theorem determinant_surjective (hl : 0<l) : Function.Surjective (determinant F K hquad l v) := by
  intro x
  obtain ⟨t,ht⟩ := MarkedUnitaryDeterminantSurjectionR6.leviDet_surjective F K hquad l v hl x
  refine ⟨(parabolicEquiv F K hquad l v).symm
    (MarkedUnitaryParabolicProjectionR6.leviInclusion F K hquad l v t),?_⟩
  change parabolicDet F K hquad l v (MarkedUnitaryParabolicProjectionR6.leviInclusion F K hquad l v t)=x
  rw [← determinant_projection,MarkedUnitaryParabolicProjectionR6.leviProjection_inclusion]
  exact ht

def parabolicQuotientEquiv (hl : 0<l) : parabolic F K hquad l v ⧸
    (special F K hquad l v).subgroupOf (parabolic F K hquad l v) ≃* normOneUnits F K hquad :=
  QuotientGroup.quotientKerEquivOfSurjective (determinant F K hquad l v)
    (determinant_surjective F K hquad l v hl)

theorem parabolic_quotient_isCyclic (hl : 0<l) :
    IsCyclic (parabolic F K hquad l v ⧸
      (special F K hquad l v).subgroupOf (parabolic F K hquad l v)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact isCyclic_of_injective (parabolicQuotientEquiv F K hquad l v hl).toMonoidHom
    (parabolicQuotientEquiv F K hquad l v hl).injective

end Feit.MarkedUnitaryInternalParabolicR6
