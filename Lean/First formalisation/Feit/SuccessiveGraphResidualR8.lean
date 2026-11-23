import Feit.SuccessiveGraphEliminationR8
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-! Eliminating graph coordinates commutes with imposing the remaining
orbit condition. The isomorphism and its inverse are actual morphisms;
the inverse uses only forward graph maps. The identification of this
diagram with the skew homogeneous-space orbit is a separate obligation. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Feit.SuccessiveGraphResidualR8
open SuccessiveGraphEliminationR8
universe v u
variable {C : Type u} [Category.{v} C]
variable {X P A Z : C} (e : X ⟶ P) (r : P ⟶ X) (he : e ≫ r=𝟙 X)
variable [HasEqualizer (r ≫ e) (𝟙 P)]
variable (orbit : A ⟶ Z) (condition : X ⟶ Z)
variable [HasPullback orbit condition]
variable [HasPullback orbit ((splitGraphIso e r he).inv ≫ condition)]

/-- The remaining orbit condition after the graph equations have been
imposed is literally the pullback of the original condition. -/
def residualIso :
    pullback orbit ((splitGraphIso e r he).inv ≫ condition) ≅ pullback orbit condition :=
  asIso (pullback.map orbit ((splitGraphIso e r he).inv ≫ condition)
    orbit condition (𝟙 A) (splitGraphIso e r he).inv (𝟙 Z)
    (by simp only [Category.comp_id,Category.id_comp])
    (by simp only [Category.comp_id]))

theorem residualIso_hom_orbit :
    (residualIso e r he orbit condition).hom ≫ pullback.fst orbit condition =
      pullback.fst orbit ((splitGraphIso e r he).inv ≫ condition) := by
  simp only [residualIso,asIso_hom,pullback.map,pullback.lift_fst,Category.comp_id]

theorem residualIso_hom_first :
    (residualIso e r he orbit condition).hom ≫ pullback.snd orbit condition =
      pullback.snd orbit ((splitGraphIso e r he).inv ≫ condition) ≫
        equalizer.ι (r ≫ e) (𝟙 P) ≫ r := by
  simp only [residualIso,asIso_hom,pullback.map,pullback.lift_snd,
    splitGraphIso_inv,Category.assoc]

theorem residualIso_inv_orbit :
    (residualIso e r he orbit condition).inv ≫
      pullback.fst orbit ((splitGraphIso e r he).inv ≫ condition) =
      pullback.fst orbit condition := by
  rw [Iso.inv_comp_eq,residualIso_hom_orbit]

theorem residualIso_inv_graph :
    (residualIso e r he orbit condition).inv ≫
      pullback.snd orbit ((splitGraphIso e r he).inv ≫ condition) =
      pullback.snd orbit condition ≫ (splitGraphIso e r he).hom := by
  apply (cancel_mono (splitGraphIso e r he).inv).mp
  rw [Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hh : (residualIso e r he orbit condition).hom ≫ pullback.snd orbit condition =
      pullback.snd orbit ((splitGraphIso e r he).inv ≫ condition) ≫
        (splitGraphIso e r he).inv := by
    simp only [residualIso,asIso_hom,pullback.map,pullback.lift_snd]
  rw [←hh,←Category.assoc,Iso.inv_hom_id,Category.id_comp]

theorem residualIso_inv_coordinates :
    (residualIso e r he orbit condition).inv ≫
      pullback.snd orbit ((splitGraphIso e r he).inv ≫ condition) ≫
        equalizer.ι (r ≫ e) (𝟙 P) = pullback.snd orbit condition ≫ e := by
  rw [←Category.assoc,residualIso_inv_graph,Category.assoc,splitGraphIso_hom_inclusion]

end Feit.SuccessiveGraphResidualR8
