import Feit.StandardLinearInductionR3
import Feit.StandardUnitaryInductionR3

/-! The actual standard inclusions preserve the nilpotence of u-1.
Positive filtration gives it in the source; the constructed changes of
coordinates and Hermitian form preserve it by literal ring maps. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardInductionUnipotentR6

def unitConjRingHom {R : Type*} [Ring R] (c : Rˣ) : R →+* R where
  toFun x := c.val * x * (c⁻¹).val
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]

theorem conjugate_sub_one {R : Type*} [Ring R] (c : Rˣ) (x : R)
    (hx : IsNilpotent (x - 1)) :
    IsNilpotent (c.val * x * (c⁻¹).val - 1) := by
  have he := hx.map (unitConjRingHom c)
  simpa only [map_sub, map_one, unitConjRingHom, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk] using he

section Linear
open CenteredUnipotentHeisenbergR2 CenteredJordanSumR2
variable (K : Type*) [Field K] {S : Type*} [Fintype S] [DecidableEq S]
  (lengths : S → ℕ) (n : ℕ) (hsize : ∑ s, lengths s = n)

theorem linear_inclusion (u : upper K lengths) :
    IsNilpotent ((StandardLinearInductionR3.inclusion K lengths n hsize u).val - 1) := by
  have hn : IsNilpotent (u.val.val - 1) :=
    WeightedMatrixFiltrationR2.isNilpotent_of_positive_filtration _ 1 (by decide) _ u.property
  have hm := hn.map
    (Matrix.reindexRingEquiv K (StandardLinearInductionR3.indexEquiv lengths n hsize)).toRingHom
  change IsNilpotent ((Matrix.reindexRingEquiv K
    (StandardLinearInductionR3.indexEquiv lengths n hsize)) u.val.val - 1)
  simpa only [map_sub, map_one, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] using hm

end Linear

section Unitary
open CenteredStandardUnitaryGroupR3 CenteredHermitianStandardIsometryR3
open HermitianIsometryGroupEquivR3 CenteredUnitaryThetaRadicalR3
variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

theorem standard_unitary (u : CenteredUnitaryFiltrationR2.unitarySubgroup F K hquad lengths)
    (hu : IsNilpotent (u.val.val - 1)) :
    IsNilpotent ((standardUnitaryEquiv F K hquad lengths u).val.val - 1) := by
  rw [standardUnitaryEquiv_val]
  have hc : IsNilpotent
      (((sourceIsometry F K hquad lengths)⁻¹ * u.val * sourceIsometry F K hquad lengths).val - 1) := by
    simpa only [Units.val_mul, inv_inv] using
      conjugate_sub_one (sourceIsometry F K hquad lengths)⁻¹ u.val.val hu
  have hm := hc.map (Matrix.reindexRingEquiv K (standardIndexEquiv lengths)).toRingHom
  change IsNilpotent ((Matrix.reindexRingEquiv K (standardIndexEquiv lengths))
    (((sourceIsometry F K hquad lengths)⁻¹ * u.val * sourceIsometry F K hquad lengths).val) - 1)
  simpa only [map_sub, map_one, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] using hm

theorem unitary_inclusion (n : ℕ) (hsize : ∑ s, lengths s = n)
    (u : upper F K hquad lengths) :
    IsNilpotent ((StandardUnitaryInductionR3.inclusion F K hquad lengths n hsize u).val.val - 1) := by
  have hn : IsNilpotent (u.val.val - 1) :=
    WeightedMatrixFiltrationR2.isNilpotent_of_positive_filtration _ 1 (by decide) _ u.property.2
  have hs := standard_unitary F K hquad lengths
    (UnitaryStaircaseInductionR3.guInclusion F K hquad lengths u) hn
  have hm := hs.map (Matrix.reindexRingEquiv K (finCongr hsize)).toRingHom
  change IsNilpotent ((Matrix.reindexRingEquiv K (finCongr hsize))
    (standardUnitaryEquiv F K hquad lengths
      (UnitaryStaircaseInductionR3.guInclusion F K hquad lengths u)).val.val - 1)
  simpa only [map_sub, map_one, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] using hm

end Unitary
end Feit.StandardInductionUnipotentR6
