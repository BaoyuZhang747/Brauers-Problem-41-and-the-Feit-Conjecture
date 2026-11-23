import Feit.MarkedUnitaryParabolicProjectionR6
import Feit.StandardUnitaryDeterminantQuotientR3

/-! The actual norm-one-valued determinant in the marked hyperbolic
coordinates, with its determinant-one subgroup transported to standard SU. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryDeterminantR6
open Matrix MarkedLinearParabolicGeometryR6 MarkedUnitaryHyperbolicFormR6
open MarkedUnitaryLeviFactorsR6 CenteredUnitaryScalarCentralizerR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open HermitianIsometryGroupEquivR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

theorem standardEquiv_det (g : hyperbolicGU F K hquad l v) :
    (standardEquiv F K hquad l v g).val.val.det=g.val.val.det := by
  rw [standardEquiv_val]
  change (Matrix.reindex (MarkedUnitaryHyperbolicFormR6.standardIndexEquiv l v)
    (MarkedUnitaryHyperbolicFormR6.standardIndexEquiv l v)
    (((isometry F K hquad l v)⁻¹*g.val*isometry F K hquad l v).val)).det=_
  rw [Matrix.det_reindex_self]
  change (((isometry F K hquad l v)⁻¹).val*g.val.val*(isometry F K hquad l v).val).det=_
  rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,
    Units.inv_mul,Matrix.det_one,one_mul]

def ambientDet : hyperbolicGU F K hquad l v →* normOneUnits F K hquad :=
  (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (2*l+v)).comp
    (standardEquiv F K hquad l v).toMonoidHom

theorem ambientDet_value (g : hyperbolicGU F K hquad l v) :
    ((ambientDet F K hquad l v g).val:K)=g.val.val.det := standardEquiv_det F K hquad l v g

def leviInclusion : unitaryLevi F K hquad l v →* hyperbolicGU F K hquad l v :=
  Subgroup.inclusion inf_le_right

def leviDet : unitaryLevi F K hquad l v →* normOneUnits F K hquad :=
  (ambientDet F K hquad l v).comp (leviInclusion F K hquad l v)

theorem leviDet_value (g : unitaryLevi F K hquad l v) :
    ((leviDet F K hquad l v g).val:K)=g.val.val.det :=
  ambientDet_value F K hquad l v (leviInclusion F K hquad l v g)

def special : Subgroup (hyperbolicGU F K hquad l v) := (ambientDet F K hquad l v).ker

theorem mem_special_iff (g : hyperbolicGU F K hquad l v) :
    g∈special F K hquad l v ↔ g.val.val.det=1 := by
  change ambientDet F K hquad l v g=1 ↔ _
  rw [Subtype.ext_iff,Units.ext_iff]
  change ((ambientDet F K hquad l v g).val:K)=1 ↔ _
  rw [ambientDet_value]

def toStandardSpecial : special F K hquad l v →* standardSU F K hquad (2*l+v) where
  toFun g := ⟨(standardEquiv F K hquad l v g.val).val,
    (mem_standardSU F K hquad _ _).mpr ⟨(standardEquiv F K hquad l v g.val).property,by
      rw [standardEquiv_det]
      exact (mem_special_iff F K hquad l v g.val).mp g.property⟩⟩
  map_one' := by
    apply Subtype.ext
    change (standardEquiv F K hquad l v 1).val=1
    exact congrArg (fun x : standardGU F K hquad (2*l+v) => x.val) (standardEquiv F K hquad l v).map_one
  map_mul' g h := by
    apply Subtype.ext
    change (standardEquiv F K hquad l v (g.val*h.val)).val=
      (standardEquiv F K hquad l v g.val).val*(standardEquiv F K hquad l v h.val).val
    exact congrArg (fun x : standardGU F K hquad (2*l+v) => x.val)
      ((standardEquiv F K hquad l v).map_mul g.val h.val)

theorem toStandardSpecial_toGU (g : special F K hquad l v) :
    toGU F K hquad (2*l+v) (toStandardSpecial F K hquad l v g)=standardEquiv F K hquad l v g.val := rfl

def specialEquiv : special F K hquad l v ≃* standardSU F K hquad (2*l+v) :=
  MulEquiv.ofBijective (toStandardSpecial F K hquad l v) ⟨by
    intro x y he
    apply Subtype.ext
    apply (standardEquiv F K hquad l v).injective
    exact congrArg (toGU F K hquad (2*l+v)) he,by
    intro g
    let u := (standardEquiv F K hquad l v).symm (toGU F K hquad (2*l+v) g)
    have hu : u∈special F K hquad l v := by
      rw [mem_special_iff,← standardEquiv_det F K hquad l v u]
      change ((standardEquiv F K hquad l v) ((standardEquiv F K hquad l v).symm
        (toGU F K hquad (2*l+v) g))).val.val.det=1
      rw [MulEquiv.apply_symm_apply]
      exact (mem_standardSU F K hquad _ g.val).mp g.property |>.2
    refine ⟨⟨u,hu⟩,?_⟩
    apply Subtype.ext
    change (standardEquiv F K hquad l v u).val=g.val
    exact congrArg (fun x : standardGU F K hquad (2*l+v) => x.val)
      ((standardEquiv F K hquad l v).apply_symm_apply (toGU F K hquad (2*l+v) g))⟩

def leviSpecial : Subgroup (unitaryLevi F K hquad l v) :=
  (special F K hquad l v).comap (leviInclusion F K hquad l v)

theorem leviDet_ker : (leviDet F K hquad l v).ker=leviSpecial F K hquad l v := rfl

instance leviSpecial_normal : (leviSpecial F K hquad l v).Normal := by
  rw [← leviDet_ker]
  infer_instance

theorem mem_leviSpecial_iff (g : unitaryLevi F K hquad l v) :
    g∈leviSpecial F K hquad l v ↔ g.val.val.det=1 :=
  mem_special_iff F K hquad l v (leviInclusion F K hquad l v g)

end Feit.MarkedUnitaryDeterminantR6
