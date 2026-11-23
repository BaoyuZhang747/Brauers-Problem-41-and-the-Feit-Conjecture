import Feit.FiniteProductMorphismPropertyR8
import Feit.HomogeneousQuotientProductGeometryR8

/-! Geometry of the literal finite product in `Over S`. All closure facts
come from actual scheme base change and composition. The constant terminal
product is treated explicitly, so there is no nonempty-family restriction. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
namespace Feit.OverFiniteProductGeometryR8
universe u
variable (S : Scheme.{u})

def constantTerminalIso (J : Type) [Fintype J] :
    (∏ᶜ fun _ : J => Over.mk (𝟙 S)) ≅ Over.mk (𝟙 S) where
  hom := Over.mkIdTerminal.from _
  inv := Pi.lift (fun _ => 𝟙 _)
  hom_inv_id := by
    apply Pi.hom_ext
    intro j
    simp only [Category.assoc, Pi.lift_π, Category.comp_id, Category.id_comp]
    exact Over.mkIdTerminal.hom_ext _ _
  inv_hom_id := Over.mkIdTerminal.hom_ext _ _

theorem constantTerminal_hom (J : Type) [Fintype J] :
    (constantTerminalIso S J).hom.left =
      (∏ᶜ fun _ : J => Over.mk (𝟙 S)).hom :=
  Over.mkIdTerminal_from_left _

theorem binary_map (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    {X Y X' Y' : Over S} (f : X ⟶ X') (g : Y ⟶ Y')
    (hf : P f.left) (hg : P g.left) : P (prod.map f g).left := by
  let q := pullback.map X.hom Y.hom X'.hom Y'.hom f.left g.left (𝟙 S)
    (by simpa using f.w.symm) (by simpa using g.w.symm)
  have hq : P q := P.pullbackMap hf hg f.w.symm g.w.symm
  have he : (prod.map f g).left = (Over.prodLeftIsoPullback X Y).hom ≫
      q ≫ (Over.prodLeftIsoPullback X' Y').inv := by
    apply (cancel_mono (Over.prodLeftIsoPullback X' Y').hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply pullback.hom_ext
    · simp only [Category.assoc, Over.prodLeftIsoPullback_hom_fst]
      rw [show q ≫ pullback.fst X'.hom Y'.hom =
        pullback.fst X.hom Y.hom ≫ f.left by exact pullback.lift_fst _ _ _]
      rw [← Category.assoc, Over.prodLeftIsoPullback_hom_fst]
      exact congrArg (fun a => a.left) (prod.map_fst f g)
    · simp only [Category.assoc, Over.prodLeftIsoPullback_hom_snd]
      rw [show q ≫ pullback.snd X'.hom Y'.hom =
        pullback.snd X.hom Y.hom ≫ g.left by exact pullback.lift_snd _ _ _]
      rw [← Category.assoc, Over.prodLeftIsoPullback_hom_snd]
      exact congrArg (fun a => a.left) (prod.map_snd f g)
  rw [he]
  exact P.comp_mem _ _ (P.of_isIso _) (P.comp_mem _ _ hq (P.of_isIso _))

theorem finite_map (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    (J : Type) [Fintype J] (X Y : J → Over S) (f : ∀ j, X j ⟶ Y j)
    (hf : ∀ j, P (f j).left) : P (CategoryTheory.Limits.Pi.map f).left := by
  exact FiniteProductMorphismPropertyR8.finite_map
    (P.inverseImage (Over.forget S))
    (fun f g hf hg => binary_map S P f g hf hg) J X Y f hf

theorem structure_map (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    (J : Type) [Fintype J] (X : J → Over S)
    (hX : ∀ j, P (X j).hom) : P (∏ᶜ X).hom := by
  let f : ∀ j, X j ⟶ Over.mk (𝟙 S) :=
    fun j => Over.homMk (X j).hom (by simp)
  have hf : P (CategoryTheory.Limits.Pi.map f).left := finite_map S P J X _ f hX
  have hi : P (∏ᶜ fun _ : J => Over.mk (𝟙 S)).hom := by
    rw [← constantTerminal_hom]
    change P ((Over.forget S).mapIso (constantTerminalIso S J)).hom
    exact P.of_isIso _
  rw [← (CategoryTheory.Limits.Pi.map f).w]
  exact P.comp_mem _ _ hf hi

theorem isAffine (J : Type) [Fintype J] (X : J → Over S)
    (hS : IsAffine S) (hX : ∀ j, IsAffine (X j).left) : IsAffine (∏ᶜ X).left := by
  letI := hS
  have ha : ∀ j, IsAffineHom (X j).hom := by
    intro j
    letI := hX j
    infer_instance
  letI := structure_map S (@IsAffineHom) J X ha
  exact isAffine_of_isAffineHom (∏ᶜ X).hom

theorem locallyOfFiniteType (J : Type) [Fintype J] (X : J → Over S)
    (hX : ∀ j, LocallyOfFiniteType (X j).hom) :
    LocallyOfFiniteType (∏ᶜ X).hom :=
  structure_map S (@LocallyOfFiniteType) J X hX

theorem quasiCompact (J : Type) [Fintype J] (X : J → Over S)
    (hX : ∀ j, QuasiCompact (X j).hom) : QuasiCompact (∏ᶜ X).hom :=
  structure_map S (@QuasiCompact) J X hX

theorem map_isClosedImmersion (J : Type) [Fintype J] (X Y : J → Over S)
    (f : ∀ j, X j ⟶ Y j) (hf : ∀ j, IsClosedImmersion (f j).left) :
    IsClosedImmersion (CategoryTheory.Limits.Pi.map f).left :=
  finite_map S (@IsClosedImmersion) J X Y f hf

end Feit.OverFiniteProductGeometryR8
