import Feit.LinearMatrixConjugationR3
import Feit.StandardSpecialUnitaryAutomorphismsR3

/-! Literal regular-group conjugation homomorphisms on original SL/SU. -/
noncomputable section
namespace Feit.RegularGroupConjugationR7
open Matrix CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

namespace Linear
variable (F : Type) [Field F] (n : ℕ)
def action : GeneralLinearGroup (Fin n) F →* MulAut (SpecialLinearGroup (Fin n) F) where
  toFun := LinearMatrixConjugationR3.specialLinear
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change (1 : Matrix (Fin n) (Fin n) F)*(x : Matrix (Fin n) (Fin n) F)*1=(x : Matrix (Fin n) (Fin n) F)
    simp only [one_mul,mul_one]
  map_mul' g h := by
    apply MulEquiv.ext
    intro x
    exact LinearMatrixConjugationR3.specialLinear_mul g h x

theorem action_square (g : GeneralLinearGroup (Fin n) F) (x : SpecialLinearGroup (Fin n) F) :
    SpecialLinearGroup.toGL (action F n g x)=g*SpecialLinearGroup.toGL x*g⁻¹ :=
  LinearMatrixConjugationR3.toGL_specialLinear g x

theorem inclusion_injective : Function.Injective (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) F →* GeneralLinearGroup (Fin n) F) := by
  intro x y h
  apply Subtype.ext
  exact congrArg Units.val h
end Linear

namespace Unitary
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ)
def action : standardGU F K hquad n →* MulAut (standardSU F K hquad n) where
  toFun := StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change 1*x.val*1⁻¹=x.val
    simp
  map_mul' g h := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change (g.val*h.val)*x.val*(g.val*h.val)⁻¹=g.val*(h.val*x.val*h.val⁻¹)*g.val⁻¹
    simp only [_root_.mul_inv_rev,mul_assoc]

theorem action_square (g : standardGU F K hquad n) (x : standardSU F K hquad n) :
    toGU F K hquad n (action F K hquad n g x)=g*toGU F K hquad n x*g⁻¹ := by
  apply Subtype.ext
  rfl

theorem inclusion_injective : Function.Injective (toGU F K hquad n) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun g : standardGU F K hquad n => g.val) h
end Unitary
end Feit.RegularGroupConjugationR7
