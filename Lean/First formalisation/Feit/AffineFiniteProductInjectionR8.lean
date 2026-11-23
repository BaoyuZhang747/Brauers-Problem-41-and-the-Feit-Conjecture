import Feit.FiniteProductMorphismPropertyR8
import Feit.GroupSchemeFiniteProductGeometryR8
import Feit.AffineSchemeInjectiveImageR8
import Feit.ImportedRingTheoryFlatDomainR6

/-! Finite products of affine morphisms with injective coordinate maps.
Tensor injectivity is proved over the actual base field, including empty
products. No dominance or surjectivity hypothesis is substituted for it. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.AffineFiniteProductInjectionR8
variable (k : Type) [Field k]

def injectiveCoordinates : MorphismProperty ((CommAlgCat k)ᵒᵖ) :=
  fun _ _ f => Function.Injective f.unop.hom

instance injectiveCoordinates_multiplicative :
    (injectiveCoordinates k).IsMultiplicative where
  id_mem _ := Function.injective_id
  comp_mem _ _ hf hg := hf.comp hg

instance injectiveCoordinates_respectsIso :
    (injectiveCoordinates k).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition
    (fun _ _ f (_ : IsIso f) => (ConcreteCategory.bijective_of_isIso f.unop).1)

def binaryIso (A B : (CommAlgCat k)ᵒᵖ) : A ⊗ B ≅ A ⨯ B where
  hom := prod.lift (CartesianMonoidalCategory.fst A B) (CartesianMonoidalCategory.snd A B)
  inv := CartesianMonoidalCategory.lift prod.fst prod.snd
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc,CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd,prod.lift_fst,prod.lift_snd,Category.id_comp]
  inv_hom_id := by
    apply prod.hom_ext <;>
      simp only [Category.assoc,CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd,prod.lift_fst,prod.lift_snd,Category.id_comp]

theorem binaryIso_natural {A B C D : (CommAlgCat k)ᵒᵖ} (f : A ⟶ C) (g : B ⟶ D) :
    (binaryIso k A B).hom ≫ prod.map f g = (f ⊗ₘ g) ≫ (binaryIso k C D).hom := by
  apply prod.hom_ext <;>
    simp only [binaryIso,Category.assoc,prod.map_fst,prod.map_snd,prod.lift_fst,
      prod.lift_snd,CartesianMonoidalCategory.tensorHom_fst,
      CartesianMonoidalCategory.tensorHom_snd,prod.lift_fst_assoc,prod.lift_snd_assoc]

theorem binary_injective {A B C D : (CommAlgCat k)ᵒᵖ} (f : A ⟶ C) (g : B ⟶ D)
    (hf : Function.Injective f.unop.hom) (hg : Function.Injective g.unop.hom) :
    Function.Injective (prod.map f g).unop.hom := by
  have ht : injectiveCoordinates k (f ⊗ₘ g) :=
    TensorProduct.map_injective_of_flat_flat f.unop.hom.toLinearMap g.unop.hom.toLinearMap hf hg
  have he : prod.map f g = (binaryIso k A B).inv ≫ (f ⊗ₘ g) ≫ (binaryIso k C D).hom := by
    rw [←binaryIso_natural,←Category.assoc]
    simp only [Iso.inv_hom_id,Category.id_comp]
  rw [he]
  exact (injectiveCoordinates k).comp_mem _ _
    ((injectiveCoordinates k).of_isIso _)
    ((injectiveCoordinates k).comp_mem _ _ ht ((injectiveCoordinates k).of_isIso _))

theorem finite_injective (J : Type) [Fintype J]
    (A B : J → (CommAlgCat k)ᵒᵖ) (f : ∀ j,A j ⟶ B j)
    (hf : ∀ j,Function.Injective (f j).unop.hom) :
    Function.Injective (CategoryTheory.Limits.Pi.map f).unop.hom :=
  FiniteProductMorphismPropertyR8.finite_map (injectiveCoordinates k)
    (fun f g hf hg => binary_injective k f g hf hg) J A B f hf

local instance specMonoidal : (algSpec (CommRingCat.of k)).Monoidal :=
  (braidedAlgSpec (R:=CommRingCat.of k)).toMonoidal

def specProductIso (J : Type) [Fintype J] (A : J → (CommAlgCat k)ᵒᵖ) :
    (algSpec (CommRingCat.of k)).obj (∏ᶜ A) ≅
      ∏ᶜ (fun j=>(algSpec (CommRingCat.of k)).obj (A j)) :=
  asIso (piComparison (algSpec (CommRingCat.of k)) A)

theorem specProductIso_projection (J : Type) [Fintype J]
    (A : J → (CommAlgCat k)ᵒᵖ) (j : J) :
    (specProductIso k J A).hom ≫ Pi.π _ j=
      (algSpec (CommRingCat.of k)).map (Pi.π A j) :=
  piComparison_comp_π (algSpec (CommRingCat.of k)) A j

theorem specProductIso_natural (J : Type) [Fintype J]
    (A B : J → (CommAlgCat k)ᵒᵖ) (f : ∀ j,A j ⟶ B j) :
    (specProductIso k J A).hom ≫
        CategoryTheory.Limits.Pi.map (fun j=>(algSpec (CommRingCat.of k)).map (f j)) =
      (algSpec (CommRingCat.of k)).map (CategoryTheory.Limits.Pi.map f) ≫
        (specProductIso k J B).hom := by
  apply Pi.hom_ext
  intro j
  rw [Category.assoc,CategoryTheory.Limits.Pi.map_π,←Category.assoc,
    specProductIso_projection,Category.assoc,specProductIso_projection,
    ←Functor.map_comp,←Functor.map_comp,CategoryTheory.Limits.Pi.map_π]

theorem specProduct_appTop_injective (J : Type) [Fintype J]
    (A B : J → (CommAlgCat k)ᵒᵖ) (f : ∀ j,A j ⟶ B j)
    (hf : ∀ j,Function.Injective (f j).unop.hom) :
    Function.Injective
      (CategoryTheory.Limits.Pi.map (fun j=>(algSpec (CommRingCat.of k)).map (f j))).left.appTop := by
  have he : CategoryTheory.Limits.Pi.map (fun j=>(algSpec (CommRingCat.of k)).map (f j)) =
      (specProductIso k J A).inv ≫
        (algSpec (CommRingCat.of k)).map (CategoryTheory.Limits.Pi.map f) ≫
          (specProductIso k J B).hom := by
    rw [←specProductIso_natural,←Category.assoc]
    simp only [Iso.inv_hom_id,Category.id_comp]
  have ha : IsIso (specProductIso k J A).inv.left := by
    change IsIso ((Over.forget _).mapIso (specProductIso k J A)).inv
    infer_instance
  have hb : IsIso (specProductIso k J B).hom.left := by
    change IsIso ((Over.forget _).mapIso (specProductIso k J B)).hom
    infer_instance
  letI := ha
  letI := hb
  have hmid : Function.Injective
      ((algSpec (CommRingCat.of k)).map (CategoryTheory.Limits.Pi.map f)).left.appTop :=
    AffineSchemeInjectiveImageR8.spec_appTop_injective _ (finite_injective k J A B f hf)
  rw [he]
  exact (ConcreteCategory.bijective_of_isIso (specProductIso k J A).inv.left.appTop).1.comp
    (hmid.comp (ConcreteCategory.bijective_of_isIso (specProductIso k J B).hom.left.appTop).1)

end Feit.AffineFiniteProductInjectionR8
