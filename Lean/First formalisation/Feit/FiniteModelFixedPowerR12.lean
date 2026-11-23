import Feit.FiniteModelFixedInclusionR12
import Feit.FiniteModelSteinbergPowerR11

/-! Positive scheme powers induce the literal powers of the same fixed-group
automorphisms. The original subgroup inclusion remains equivariant. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.FiniteModelFixedPowerR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemePointEndPowerR11 FiniteModelFixedActionR12 FiniteModelFixedInclusionR12

variable (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
variable (G : Grp (Over (Spec (CommRingCat.of k))))

theorem fixedAut_pow_val (sigma F : End G) (hc : Commute F sigma)
    (hD : FiniteModelSteinbergR11.Domain K k G sigma)
    (d : ℕ) (x : fixedPoints k F) :
    ((fixedAut k G K sigma F hc hD ^ d) x).val = pointEnd k (sigma ^ d) x.val := by
  change ((CommutingFixedRestrictionR12.automorphism (pointEnd k F) (pointEnd k sigma)
    (point_commute k G F sigma hc)
    (FiniteModelPointBijectivityR12.point_bijective K k G sigma hD) ^ d) x).val = _
  rw [CommutingFixedRestrictionR12.automorphism_pow_val, iterate_apply]
  rfl

theorem fixedAut_pow (sigma F : End G) (hc : Commute F sigma)
    (hD : FiniteModelSteinbergR11.Domain K k G sigma) (d : ℕ) (hd : 0 < d) :
    fixedAut k G K (sigma ^ d) F (hc.pow_right d)
      (FiniteModelSteinbergPowerR11.domain_power K k G sigma hD d hd) =
      fixedAut k G K sigma F hc hD ^ d := by
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  exact (fixedAut_pow_val K k G sigma F hc hD d x).symm

theorem fixedMap_pow_equivariant
    (H : Grp (Over (Spec (CommRingCat.of k)))) (i : H ⟶ G)
    (FH : End H) (F : End G) (hF : FH ≫ i = i ≫ F)
    (tauH : End H) (tau : End G) (hi : tauH ≫ i = i ≫ tau)
    (hcH : Commute FH tauH) (hcG : Commute F tau)
    (hDH : FiniteModelSteinbergR11.Domain K k H tauH)
    (hDG : FiniteModelSteinbergR11.Domain K k G tau) (d : ℕ)
    (x : fixedPoints k FH) :
    fixedMap k i FH F hF ((fixedAut k H K tauH FH hcH hDH ^ d) x) =
      (fixedAut k G K tau F hcG hDG ^ d) (fixedMap k i FH F hF x) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [pow_succ', MulAut.mul_apply,
      fixedMap_equivariant k K i FH F hF tauH tau hi hcH hcG hDH hDG, ih]

end Feit.FiniteModelFixedPowerR12
