import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! Actual categorical elimination of successive graph coordinates. The
inverse to first projection uses the supplied forward morphisms only.
This is the graph portion of the skew Lang comparison; the actual product
quotient and residual orbit-pullback identifications remain separate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Feit.SuccessiveGraphEliminationR8
universe v u w
variable {C : Type u} [Category.{v} C]

section SplitGraph
variable {X P : C} (e : X ⟶ P) (r : P ⟶ X) (he : e ≫ r=𝟙 X)
  [HasEqualizer (r ≫ e) (𝟙 P)]

def splitGraphIso : X ≅ equalizer (r ≫ e) (𝟙 P) where
  hom := equalizer.lift e (by rw [←Category.assoc,he,Category.id_comp,Category.comp_id])
  inv := equalizer.ι (r ≫ e) (𝟙 P) ≫ r
  hom_inv_id := by rw [←Category.assoc,equalizer.lift_ι,he]
  inv_hom_id := by
    apply equalizer.hom_ext
    simp only [Category.assoc,equalizer.lift_ι,Category.id_comp]
    simpa only [Category.assoc,Category.comp_id] using equalizer.condition (r ≫ e) (𝟙 P)

theorem splitGraphIso_hom_inclusion :
    (splitGraphIso e r he).hom ≫ equalizer.ι (r ≫ e) (𝟙 P)=e :=
  equalizer.lift_ι _ _

theorem splitGraphIso_inv :
    (splitGraphIso e r he).inv=equalizer.ι (r ≫ e) (𝟙 P) ≫ r := rfl
end SplitGraph

section Coordinates
variable {J : Type w} (X : J → C) [HasProduct X] (zero : J)
  (forward : ∀i,X zero ⟶ X i) (hzero : forward zero=𝟙 (X zero))

/-- The actual morphism x ↦ (forward_i x)_i; no inverse of a forward map is used. -/
def graphEmbedding : X zero ⟶ ∏ᶜ X := Pi.lift forward

theorem graphEmbedding_projection (i : J) :
    graphEmbedding X zero forward ≫ Pi.π X i=forward i := Pi.lift_π _ _

include hzero in
theorem graphEmbedding_first :
    graphEmbedding X zero forward ≫ Pi.π X zero=𝟙 (X zero) :=
  (graphEmbedding_projection X zero forward zero).trans hzero

variable [HasEqualizer (Pi.π X zero ≫ graphEmbedding X zero forward) (𝟙 (∏ᶜ X))]

def coordinateIso : X zero ≅
    equalizer (Pi.π X zero ≫ graphEmbedding X zero forward) (𝟙 (∏ᶜ X)) :=
  splitGraphIso (graphEmbedding X zero forward) (Pi.π X zero)
    (graphEmbedding_first X zero forward hzero)

theorem coordinateIso_hom (i : J) :
    (coordinateIso X zero forward hzero).hom ≫
      equalizer.ι (Pi.π X zero ≫ graphEmbedding X zero forward) (𝟙 (∏ᶜ X)) ≫
        Pi.π X i=forward i := by
  rw [coordinateIso,←Category.assoc,splitGraphIso_hom_inclusion,graphEmbedding_projection]

theorem coordinate_relation (i : J) :
    equalizer.ι (Pi.π X zero ≫ graphEmbedding X zero forward) (𝟙 (∏ᶜ X)) ≫ Pi.π X i=
      (equalizer.ι (Pi.π X zero ≫ graphEmbedding X zero forward) (𝟙 (∏ᶜ X)) ≫
        Pi.π X zero) ≫ forward i := by
  have h := congrArg (fun a => a ≫ Pi.π X i)
    (equalizer.condition (Pi.π X zero ≫ graphEmbedding X zero forward) (𝟙 (∏ᶜ X)))
  simpa only [Category.assoc,Category.comp_id,Category.id_comp,graphEmbedding_projection] using h.symm
end Coordinates
end Feit.SuccessiveGraphEliminationR8
