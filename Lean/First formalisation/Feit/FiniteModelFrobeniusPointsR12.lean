import Feit.FiniteModelSteinbergR11
import Mathlib.CategoryTheory.HomCongr

/-! The genuine finite-field Frobenius is bijective on algebraically closed
field points. This uses roots of X^q-a, not Lang surjectivity, and does not
assume the field extension is algebraic. No scheme inverse is asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.FiniteModelFrobeniusPointsR12

variable (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
  [IsAlgClosed L]

theorem field_bijective : Function.Bijective (FiniteField.frobeniusAlgHom F L) := by
  refine ⟨(FiniteField.frobeniusAlgHom F L).toRingHom.injective, ?_⟩
  intro x
  change ∃ z : L, z ^ Fintype.card F = x
  exact IsAlgClosed.exists_pow_nat_eq x Fintype.card_pos

theorem model_point_bijective
    (G0 : Grp (Over (Spec (CommRingCat.of F)))) (f0 : End G0)
    (hfrob : ∀ x : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F L)) ⟶ G0.X,
      x ≫ f0.hom.hom = (algSpec (CommRingCat.of F)).map
        (CommAlgCat.ofHom (FiniteField.frobeniusAlgHom F L)).op ≫ x) :
    Function.Bijective (fun x :
      (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F L)) ⟶ G0.X =>
        x ≫ f0.hom.hom) := by
  let a : L ≃ₐ[F] L := AlgEquiv.ofBijective
    (FiniteField.frobeniusAlgHom F L) (field_bijective F L)
  let u := (algSpec (CommRingCat.of F)).mapIso (CommAlgCat.isoMk a).op
  let e := u.symm.homCongr (Iso.refl G0.X)
  have hfun : (fun x :
      (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F L)) ⟶ G0.X =>
        x ≫ f0.hom.hom) = e := by
    funext x
    change x ≫ f0.hom.hom = u.hom ≫ x ≫ 𝟙 G0.X
    rw [Category.comp_id]
    exact hfrob x
  exact hfun.symm ▸ e.bijective

end Feit.FiniteModelFrobeniusPointsR12
