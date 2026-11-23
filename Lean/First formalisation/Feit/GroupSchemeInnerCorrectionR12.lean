import Feit.GroupSchemeInnerEndR12
import Feit.InnerCorrectionPowerR12

/-! The ordered correction identity on actual represented group schemes.
An actual scheme return and its ordered point norm give the corrected
scheme return and commutation. Equality is not inferred from field points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeInnerCorrectionR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 LangNormCarrier

variable (k : Type) [Field k]
variable (G : Grp (Over (Spec (CommRingCat.of k))))

theorem corrected_power (sigma : End G) (b : base k ⟶ G.X) (m : ℕ) :
    (innerEnd k G b * sigma) ^ m =
      innerEnd k G (twistedProduct (pointEnd k sigma) b m) * sigma ^ m :=
  InnerCorrectionPowerR12.corrected_power (pointEnd k sigma)
    (innerEnd k G) sigma (innerEnd_natural k G sigma) b m

theorem corrected_return (sigma F : End G) (y b : base k ⟶ G.X) (m : ℕ)
    (hreturn : sigma ^ m = innerEnd k G y * F)
    (hnorm : twistedProduct (pointEnd k sigma) b m = y⁻¹) :
    (innerEnd k G b * sigma) ^ m = F := by
  rw [corrected_power, hnorm, hreturn, ← mul_assoc, ← map_mul,
    inv_mul_cancel, map_one, one_mul]

theorem corrected_commute (sigma F : End G) (y b : base k ⟶ G.X) (m : ℕ)
    (hreturn : sigma ^ m = innerEnd k G y * F)
    (hnorm : twistedProduct (pointEnd k sigma) b m = y⁻¹) :
    Commute (innerEnd k G b * sigma) F := by
  rw [← corrected_return k G sigma F y b m hreturn hnorm]
  exact Commute.self_pow _ _

end Feit.GroupSchemeInnerCorrectionR12
