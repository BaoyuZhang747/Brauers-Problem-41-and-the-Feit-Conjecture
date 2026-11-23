import Feit.MarkedUnitaryDeterminantR6

/-! The same actual parabolic projection restricts surjectively to its
determinant-one intersection and the determinant-one paired Levi. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitarySpecialProjectionR6
open Matrix MarkedLinearParabolicGeometryR6 MarkedUnitaryHyperbolicFormR6
open MarkedUnitaryLeviFactorsR6 MarkedUnitaryDeterminantR6
open CenteredUnitaryScalarCentralizerR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

def parabolicInclusion : MarkedUnitaryFlagR6.parabolic F K hquad l v →* hyperbolicGU F K hquad l v :=
  Subgroup.inclusion inf_le_right

def parabolicDet : MarkedUnitaryFlagR6.parabolic F K hquad l v →* normOneUnits F K hquad :=
  (ambientDet F K hquad l v).comp (parabolicInclusion F K hquad l v)

theorem parabolicDet_value (g : MarkedUnitaryFlagR6.parabolic F K hquad l v) :
    ((parabolicDet F K hquad l v g).val:K)=g.val.val.det :=
  ambientDet_value F K hquad l v (parabolicInclusion F K hquad l v g)

theorem determinant_projection (g : MarkedUnitaryFlagR6.parabolic F K hquad l v) :
    leviDet F K hquad l v (MarkedUnitaryParabolicProjectionR6.leviProjection F K hquad l v g)=
      parabolicDet F K hquad l v g := by
  apply Subtype.ext
  apply Units.ext
  rw [leviDet_value,parabolicDet_value,MarkedUnitaryParabolicProjectionR6.leviProjection_val]
  exact MarkedLinearParabolicProjectionR6.diagonalPart_det K l v g.val.val g.property.1

def parabolicSpecial : Subgroup (MarkedUnitaryFlagR6.parabolic F K hquad l v) :=
  (parabolicDet F K hquad l v).ker

instance parabolicSpecial_normal : (parabolicSpecial F K hquad l v).Normal := by
  unfold parabolicSpecial
  infer_instance

theorem mem_parabolicSpecial_iff (g : MarkedUnitaryFlagR6.parabolic F K hquad l v) :
    g∈parabolicSpecial F K hquad l v ↔ g.val.val.det=1 := by
  change ambientDet F K hquad l v (parabolicInclusion F K hquad l v g)=1 ↔ _
  exact mem_special_iff F K hquad l v (parabolicInclusion F K hquad l v g)

def specialProjection : parabolicSpecial F K hquad l v →* leviSpecial F K hquad l v :=
  ((MarkedUnitaryParabolicProjectionR6.leviProjection F K hquad l v).comp
    (parabolicSpecial F K hquad l v).subtype).codRestrict _ (fun g => by
      change leviDet F K hquad l v
        (MarkedUnitaryParabolicProjectionR6.leviProjection F K hquad l v g.val)=1
      rw [determinant_projection]
      exact g.property)

theorem specialProjection_square (g : parabolicSpecial F K hquad l v) :
    (specialProjection F K hquad l v g).val=
      MarkedUnitaryParabolicProjectionR6.leviProjection F K hquad l v g.val := rfl

def specialLeviInclusion : leviSpecial F K hquad l v →* parabolicSpecial F K hquad l v :=
  ((MarkedUnitaryParabolicProjectionR6.leviInclusion F K hquad l v).comp
    (leviSpecial F K hquad l v).subtype).codRestrict _ (fun g => by
      change parabolicDet F K hquad l v
        (MarkedUnitaryParabolicProjectionR6.leviInclusion F K hquad l v g.val)=1
      rw [← determinant_projection,MarkedUnitaryParabolicProjectionR6.leviProjection_inclusion]
      exact g.property)

theorem specialProjection_inclusion (g : leviSpecial F K hquad l v) :
    specialProjection F K hquad l v (specialLeviInclusion F K hquad l v g)=g := by
  apply Subtype.ext
  exact MarkedUnitaryParabolicProjectionR6.leviProjection_inclusion F K hquad l v g.val

theorem specialProjection_surjective : Function.Surjective (specialProjection F K hquad l v) :=
  fun g => ⟨specialLeviInclusion F K hquad l v g,specialProjection_inclusion F K hquad l v g⟩

end Feit.MarkedUnitarySpecialProjectionR6
