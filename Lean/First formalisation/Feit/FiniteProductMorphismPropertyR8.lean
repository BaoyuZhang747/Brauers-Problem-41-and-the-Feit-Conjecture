import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.Data.Fintype.Option

/-! Finite-product closure from binary-product closure, with the empty
family proved explicitly. This is a categorical helper, not an additional
geometric hypothesis in the concrete scheme consumers. -/

noncomputable section
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
namespace Feit.FiniteProductMorphismPropertyR8
universe v u
variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]

def emptyIso {J : Type} [Fintype J] [IsEmpty J] (X Y : J → C) :
    (∏ᶜ X) ≅ (∏ᶜ Y) where
  hom := Pi.lift (fun j => isEmptyElim j)
  inv := Pi.lift (fun j => isEmptyElim j)
  hom_inv_id := by apply Pi.hom_ext; intro j; exact isEmptyElim j
  inv_hom_id := by apply Pi.hom_ext; intro j; exact isEmptyElim j

def optionIso {J : Type} [Fintype J] (X : Option J → C) :
    (∏ᶜ X) ≅ X none ⨯ (∏ᶜ fun j => X (some j)) where
  hom := prod.lift (Pi.π X none) (Pi.lift (fun j => Pi.π X (some j)))
  inv := Pi.lift (fun j => match j with
    | none => prod.fst
    | some j => prod.snd ≫ Pi.π (fun j => X (some j)) j)
  hom_inv_id := by
    apply Pi.hom_ext
    intro j
    cases j <;> simp [Category.assoc, Pi.lift_π, prod.lift_fst, prod.lift_snd,
      prod.lift_snd_assoc]
  inv_hom_id := by
    apply prod.hom_ext
    · simp [Category.assoc, Pi.lift_π, prod.lift_fst, prod.lift_snd]
    · apply Pi.hom_ext
      intro j
      simp [Category.assoc, Pi.lift_π, prod.lift_fst, prod.lift_snd]

theorem option_map {J : Type} [Fintype J] (X Y : Option J → C)
    (f : ∀ j, X j ⟶ Y j) :
    (optionIso X).hom ≫ prod.map (f none) (CategoryTheory.Limits.Pi.map (fun j => f (some j))) =
      CategoryTheory.Limits.Pi.map f ≫ (optionIso Y).hom := by
  apply prod.hom_ext
  · simp [optionIso, Category.assoc, Pi.lift_π, prod.lift_fst, prod.lift_snd]
  · apply Pi.hom_ext
    intro j
    simp [optionIso, Category.assoc, Pi.lift_π, prod.lift_fst, prod.lift_snd]

theorem reindex_map {J K : Type} [Fintype J] [Fintype K] (e : J ≃ K)
    (X Y : K → C) (f : ∀ j, X j ⟶ Y j) :
    CategoryTheory.Limits.Pi.map f = (Pi.reindex e X).inv ≫
      CategoryTheory.Limits.Pi.map (f := X ∘ e) (g := Y ∘ e)
        (fun j => f (e j)) ≫ (Pi.reindex e Y).hom := by
  apply Pi.hom_ext
  intro j
  obtain ⟨j, rfl⟩ := e.surjective j
  simp only [Category.assoc, Pi.reindex_hom_π,
    CategoryTheory.Limits.Pi.map_π, Pi.reindex_inv_π_assoc]

theorem finite_map (P : MorphismProperty C) [P.IsMultiplicative] [P.RespectsIso]
    (hbinary : ∀ {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      P f → P g → P (prod.map f g))
    (J : Type) [Fintype J] (X Y : J → C) (f : ∀ j, X j ⟶ Y j)
    (hf : ∀ j, P (f j)) : P (CategoryTheory.Limits.Pi.map f) := by
  classical
  have h : ∀ (J : Type) [Fintype J] (X Y : J → C)
      (f : ∀ j, X j ⟶ Y j), (∀ j, P (f j)) → P (CategoryTheory.Limits.Pi.map f) := by
    intro J _
    refine Fintype.induction_empty_option
      (P := fun J _ => ∀ (X Y : J → C) (f : ∀ j, X j ⟶ Y j),
        (∀ j, P (f j)) → P (CategoryTheory.Limits.Pi.map f)) ?_ ?_ ?_ J
    · intro J K _ e ih X Y f hf
      letI : Fintype J := Fintype.ofEquiv K e.symm
      have hp := ih (X ∘ e) (Y ∘ e) (fun j => f (e j)) (fun j => hf (e j))
      rw [reindex_map e X Y f]
      exact P.comp_mem _ _ (P.of_isIso _)
        (P.comp_mem _ _ hp (P.of_isIso _))
    · intro X Y f hf
      have he : CategoryTheory.Limits.Pi.map f = (emptyIso X Y).hom := by
        apply Pi.hom_ext
        intro j
        exact PEmpty.elim j
      rw [he]
      exact P.of_isIso _
    · intro J _ ih X Y f hf
      have hp := hbinary (f none) (CategoryTheory.Limits.Pi.map (fun j => f (some j))) (hf none)
        (ih (fun j => X (some j)) (fun j => Y (some j))
          (fun j => f (some j)) (fun j => hf (some j)))
      have he : CategoryTheory.Limits.Pi.map f = (optionIso X).hom ≫
          prod.map (f none) (CategoryTheory.Limits.Pi.map (fun j => f (some j))) ≫ (optionIso Y).inv := by
        rw [← Category.assoc, option_map]
        simp
      rw [he]
      exact P.comp_mem _ _ (P.of_isIso _)
        (P.comp_mem _ _ hp (P.of_isIso _))
  exact h J X Y f hf

end Feit.FiniteProductMorphismPropertyR8
