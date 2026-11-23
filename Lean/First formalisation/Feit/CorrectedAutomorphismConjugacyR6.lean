import Feit.CorrectedAutomorphismNormR6

/-! Literal conjugation and the exact equation for removing an ordered defect.
An actual Lang witness is retained as data; its existence or subgroup location
is not asserted. -/
noncomputable section
namespace Feit.CorrectedAutomorphismConjugacyR6
open CorrectedAutomorphismNormR6
variable {G : Type*} [Group G]

theorem conjugate_corrected (f : MulAut G) (y t : G) :
    MulAut.conj t*(MulAut.conj y*f)*(MulAut.conj t)⁻¹=
      MulAut.conj (t*y*(f t)⁻¹)*f := by
  apply MulEquiv.ext
  intro g
  change t*(y*f (t⁻¹*g*t)*y⁻¹)*t⁻¹=
    (t*y*(f t)⁻¹)*f g*(t*y*(f t)⁻¹)⁻¹
  rw [map_mul,map_mul,map_inv]
  group

theorem adjusted_norm_one_iff (f F : MulAut G) (r : ℕ) (hroot : f^r=F)
    (y t : G) :
    orderedNorm f (t*y*(f t)⁻¹) r=1 ↔ t⁻¹*F t=orderedNorm f y r := by
  rw [norm_coboundary_root f F r hroot]
  constructor
  · intro h
    calc
      t⁻¹*F t = t⁻¹*(t*orderedNorm f y r*(F t)⁻¹)*(F t) := by rw [h,mul_one]
      _ = orderedNorm f y r := by group
  · intro h
    rw [←h]
    group

theorem adjusted_power_of_lang (f F : MulAut G) (r : ℕ) (hroot : f^r=F)
    (y t : G) (ht : t⁻¹*F t=orderedNorm f y r) :
    (MulAut.conj (t*y*(f t)⁻¹)*f)^r=F := by
  rw [corrected_power_root f F r hroot,
    (adjusted_norm_one_iff f F r hroot y t).mpr ht]
  simp

theorem conjugated_power_of_lang (f F : MulAut G) (r : ℕ) (hroot : f^r=F)
    (y t : G) (ht : t⁻¹*F t=orderedNorm f y r) :
    (MulAut.conj t*(MulAut.conj y*f)*(MulAut.conj t)⁻¹)^r=F := by
  rw [conjugate_corrected]
  exact adjusted_power_of_lang f F r hroot y t ht

end Feit.CorrectedAutomorphismConjugacyR6
