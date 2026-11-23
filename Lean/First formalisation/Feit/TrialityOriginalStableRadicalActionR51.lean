import Feit.ClosedGroupSchemeFactorR8
import Feit.GroupSchemeImageAutomorphismR8
import Feit.E6O7AlgebraicSeriesPairR45

/-! Restrict the original ambient action to the SAME counted stable radical,
then to its Frobenius image. Closed-image covariance supplies both actual
radical automorphisms; coherence follows by the retained monic restriction
API. The image action uses only the morphism i followed by Phi, and never
an inverse scheme Frobenius. The family type is reused as a closed-image
dictionary; no Levi classification is needed for this construction. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalStableRadicalActionR51
open E6O7AlgebraicSeriesPairR45

variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  {B X : Type} [Group B] [MulAction B X]
  (D : LeviImages k G (X := X)) (ambient : B →* Aut G)
  (himage : ∀ b y, (D.inclusion (b • y)).hom.hom.left.ker =
    (D.inclusion y ≫ (ambient b).hom).hom.hom.left.ker)
  (x : X) (hx : ∀ b : B, b • x = x)

include himage hx in
theorem selected_image (b : B) :
    (D.inclusion x).hom.hom.left.ker =
      (D.inclusion x ≫ (ambient b).hom).hom.hom.left.ker := by
  have he := himage b x
  rw [hx b] at he
  exact he

def radicalEnd (b : B) : End (D.group x) :=
  ClosedGroupSchemeFactorR8.lift k (D.inclusion x)
    (D.inclusion x ≫ (ambient b).hom) (D.closed x)
    (selected_image k G D ambient himage x hx b).le

theorem radicalEnd_square (b : B) :
    radicalEnd k G D ambient himage x hx b ≫ D.inclusion x =
      D.inclusion x ≫ (ambient b).hom :=
  ClosedGroupSchemeFactorR8.lift_fac k (D.inclusion x)
    (D.inclusion x ≫ (ambient b).hom) (D.closed x)
    (selected_image k G D ambient himage x hx b).le

theorem radicalEnd_inverse (b : B) :
    radicalEnd k G D ambient himage x hx b ≫
      radicalEnd k G D ambient himage x hx b⁻¹ = 𝟙 (D.group x) := by
  letI := D.closed x
  letI := GroupSchemeImageAutomorphismR8.inclusion_mono k (D.inclusion x)
  apply (cancel_mono (D.inclusion x)).mp
  rw [Category.assoc, radicalEnd_square, ← Category.assoc,
    radicalEnd_square, Category.assoc, map_inv]
  change D.inclusion x ≫ ((ambient b).hom ≫ (ambient b).inv) =
    𝟙 (D.group x) ≫ D.inclusion x
  rw [Iso.hom_inv_id, Category.comp_id, Category.id_comp]

def radicalAut (b : B) : Aut (D.group x) where
  hom := radicalEnd k G D ambient himage x hx b
  inv := radicalEnd k G D ambient himage x hx b⁻¹
  hom_inv_id := radicalEnd_inverse k G D ambient himage x hx b
  inv_hom_id := by
    simpa only [inv_inv] using radicalEnd_inverse k G D ambient himage x hx b⁻¹

def radicalAction : B →* Aut (D.group x) := by
  letI := D.closed x
  letI := GroupSchemeImageAutomorphismR8.inclusion_mono k (D.inclusion x)
  exact SchemeAutomorphismRestrictionR8.action (D.inclusion x) ambient
    (fun b => ⟨radicalAut k G D ambient himage x hx b,
      (radicalEnd_square k G D ambient himage x hx b).symm⟩)

theorem radicalAction_square (b : B) :
    D.inclusion x ≫ (ambient b).hom =
      (radicalAction k G D ambient himage x hx b).hom ≫ D.inclusion x := by
  letI := D.closed x
  letI := GroupSchemeImageAutomorphismR8.inclusion_mono k (D.inclusion x)
  exact SchemeAutomorphismRestrictionR8.action_square (D.inclusion x) ambient
    (fun b => ⟨radicalAut k G D ambient himage x hx b,
      (radicalEnd_square k G D ambient himage x hx b).symm⟩) b

variable (F : End G) (hcomm : ∀ b, (ambient b).hom ≫ F = F ≫ (ambient b).hom)

include hcomm in
theorem image_source_square (b : B) :
    (D.inclusion x ≫ F) ≫ (ambient b).hom =
      (radicalAction k G D ambient himage x hx b).hom ≫ (D.inclusion x ≫ F) := by
  rw [Category.assoc, ← hcomm, ← Category.assoc, radicalAction_square, Category.assoc]

variable {V : Grp (Over (Spec (CommRingCat.of k)))} (j : V ⟶ G)
  [IsClosedImmersion j.hom.hom.left]
  (hF : (D.inclusion x ≫ F).hom.hom.left.ker = j.hom.hom.left.ker)

def imageAction : B →* Aut V :=
  GroupSchemeImageAutomorphismR8.action k (D.inclusion x ≫ F) j hF ambient
    (radicalAction k G D ambient himage x hx)
    (image_source_square k G D ambient himage x hx F hcomm)

theorem imageAction_square (b : B) :
    j ≫ (ambient b).hom =
      (imageAction k G D ambient himage x hx F hcomm j hF b).hom ≫ j :=
  GroupSchemeImageAutomorphismR8.action_square k (D.inclusion x ≫ F) j hF ambient
    (radicalAction k G D ambient himage x hx)
    (image_source_square k G D ambient himage x hx F hcomm) b

#check radicalAction
#check radicalAction_square
#check imageAction
#check imageAction_square
end Feit.TrialityOriginalStableRadicalActionR51
