import Feit.GroupSchemeInnerCorrectionR12
import Feit.GroupSchemePointEndPowerR11
import Feit.EndomorphismLangInnerTwistR12
import Feit.FiniteModelSteinbergGeneralR11

/-! Actual scheme correction from Lang surjectivity for the original return.
The inner-twisted iterate needs no new finite-model witness or Lang input.
The final return and commutation are equalities of scheme endomorphisms. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeLangCorrectionR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeInnerCorrectionR12 LangNormCarrier

variable (k : Type) [Field k]
variable (G : Grp (Over (Spec (CommRingCat.of k))))

theorem point_return (sigma F : End G) (y : base k ⟶ G.X) (m : ℕ)
    (hreturn : sigma ^ m = innerEnd k G y * F) (x : base k ⟶ G.X) :
    (pointEnd k sigma)^[m] x = y * pointEnd k F x * y⁻¹ := by
  calc
    (pointEnd k sigma)^[m] x = x ≫ (sigma ^ m).hom.hom :=
      GroupSchemePointEndPowerR11.iterate_apply k sigma m x
    _ = (x ≫ F.hom.hom) ≫ (innerEnd k G y).hom.hom := by
      rw [hreturn]
      exact (Category.assoc _ _ _).symm
    _ = y * pointEnd k F x * y⁻¹ := by
      change pointEnd k (innerEnd k G y) (pointEnd k F x) = _
      exact innerEnd_point k G y (pointEnd k F x)

theorem exists_correction (sigma F : End G) (y : base k ⟶ G.X) (m : ℕ)
    (hreturn : sigma ^ m = innerEnd k G y * F)
    (hLang : Function.Surjective (fun x : base k ⟶ G.X => x⁻¹ * pointEnd k F x)) :
    ∃ b : base k ⟶ G.X,
      twistedProduct (pointEnd k sigma) b m = y⁻¹ ∧
      (innerEnd k G b * sigma) ^ m = F ∧
      Commute (innerEnd k G b * sigma) F := by
  obtain ⟨b, hb, _, _⟩ := EndomorphismLangInnerTwistR12.exists_correction_of_lang
    (pointEnd k sigma) (pointEnd k F) y m
    (point_return k G sigma F y m hreturn) hLang
  exact ⟨b, hb, corrected_return k G sigma F y b m hreturn hb,
    corrected_commute k G sigma F y b m hreturn hb⟩

theorem exists_correction_of_domain
    (K : Type) [Field K] [Fintype K] [Algebra K k] [IsAlgClosed k]
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (sigma F : End G) (hDomain : FiniteModelSteinbergR11.Domain K k G F)
    (y : base k ⟶ G.X) (m : ℕ)
    (hreturn : sigma ^ m = innerEnd k G y * F) :
    ∃ b : base k ⟶ G.X,
      twistedProduct (pointEnd k sigma) b m = y⁻¹ ∧
      (innerEnd k G b * sigma) ^ m = F ∧
      Commute (innerEnd k G b * sigma) F :=
  exists_correction k G sigma F y m hreturn (hLang K k G F hDomain)

end Feit.GroupSchemeLangCorrectionR12
