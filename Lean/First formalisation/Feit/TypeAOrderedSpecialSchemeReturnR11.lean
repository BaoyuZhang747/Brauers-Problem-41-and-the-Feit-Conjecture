import Feit.TypeAOrderedSpecialReturnR11

/-! The normalized coordinate-zero return is an equality of actual group
scheme morphisms. Affineness supplies a universal algebra point; equality
is not inferred merely from points over the algebraically closed field. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOrderedSpecialSchemeReturnR11
attribute [local instance] TypeAProductSpecialPointsR10.overFiniteLimits
  TypeAProductSpecialPointsR10.groupFiniteLimits
open TypeAProductSpecialPointsR10 TypeAProductPolynomialPointsR11

theorem affine_hom_ext (L : Type) [Field L]
    (X Y : Over (Spec (CommRingCat.of L))) [IsAffine X.left]
    (f g : X ⟶ Y)
    (h : ∀ (A : CommAlgCat L)
      (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ X), x ≫ f = x ≫ g) : f = g := by
  obtain ⟨A, ⟨e⟩⟩ :=
    (AlgebraicGeometry.essImage_algSpec (R := CommRingCat.of L) (G := X)).mpr
      (inferInstance : IsAffine X.left)
  exact (cancel_epi e.hom).mp (h A.unop e.hom)

variable (n : ℕ) (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (b epsilon : Bool)
  (v E : Equiv.Perm I) (H : Fin (n+1) → GeneralLinearGroup I L)
local notation "Gs" => (fun _ : Fin (n+1) => specialScheme L I)

theorem zero_return (hH : H 0 = 1) :
    ((TypeAOrderedSpecialReturnR11.word n L I p k b epsilon v E H) ^ (n+1)) ≫
        Pi.π Gs 0 =
      Pi.π Gs 0 ≫ SpecialLinearPolynomialSchemeR8.word L I p (k*(n+1)) epsilon E := by
  letI : IsAffine (∏ᶜ Gs).X.left :=
    GroupSchemeFiniteProductGeometryR8.isAffine L (Fin (n+1)) Gs (fun _ => by
      change IsAffine (Spec (CommRingCat.of
        (SpecialLinearCentralizerCoordinateR6.SpecialRing L I (fun _ => 0))))
      infer_instance)
  apply Grp.hom_ext
  apply affine_hom_ext L
  intro A x
  apply (SpecialLinearAmbientSchemeR6.ambientPointEquiv L I A).injective
  apply SpecialLinearGroup.toGL_injective
  have h := TypeAOrderedSpecialReturnR11.zero_point n L I p k b epsilon v E H hH A x
  simp only [Grp.comp_hom_hom, ← Category.assoc]
  rw [SpecialLinearPolynomialSchemeR8.word_point]
  change matrixTuple L (Fin (n+1)) I A
      (x ≫ ((TypeAOrderedSpecialReturnR11.word n L I p k b epsilon v E H) ^ (n+1)).hom.hom) 0 =
    SpecialLinearGroup.toGL
      (SpecialLinearFrobeniusConjugacySchemeR8.operation L I p (k*(n+1)) epsilon A E
        (SpecialLinearAmbientSchemeR6.ambientPointEquiv L I A
          (x ≫ (Pi.π Gs 0).hom.hom)))
  rw [TypeATorusForwardConjugationR8.operation_toGL_local]
  exact h

end Feit.TypeAOrderedSpecialSchemeReturnR11
