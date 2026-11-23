import Feit.SemidirectFrobeniusRootR7

/-! Exact full semidirect coordinates for pure-graph square and field-power
comparison. Neither central factors nor the Frobenius coordinate are erased. -/
noncomputable section
namespace Feit.SemidirectWordComparisonR7
open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7
variable (G : Type*) [Group G]

theorem same_right_ratio (f : MulAut G) (y z : G) :
    element G y f*(element G z f)⁻¹=element G (y*z⁻¹) 1 := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply SemidirectProduct.ext
  · change y=(y*z⁻¹)*(1:MulAut G) z
    change y=(y*z⁻¹)*z
    group
  · change f=1*f
    exact (one_mul f).symm

theorem square (g : MulAut G) (hg : g^2=1) (z : G) :
    (element G z g)^2=element G (z*g z) 1 := by
  rw [element_power,hg]
  congr 1
  simp [orderedNorm]

theorem power_compare (f g F : MulAut G) (r : ℕ) (hroot : f^r=g*F) (y z : G) :
    (element G y f)^r*(element G z g*element G 1 F)⁻¹=
      element G (orderedNorm f y r*z⁻¹) 1 := by
  have he : element G z g*element G 1 F=element G z (g*F) := by
    apply SemidirectProduct.ext
    · change z*g 1=z
      rw [map_one,mul_one]
    · rfl
  rw [element_power,hroot,he,same_right_ratio]

end Feit.SemidirectWordComparisonR7
