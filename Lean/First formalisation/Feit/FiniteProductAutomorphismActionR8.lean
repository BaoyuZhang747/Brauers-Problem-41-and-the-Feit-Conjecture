import Feit.HomogeneousQuotientFiniteProductR8

/-! Literal componentwise automorphisms and actions on a categorical
product. Projection equations determine the actual action, including the
empty product; no equivariance property is assumed. -/
noncomputable section
open CategoryTheory Limits
namespace Feit.FiniteProductAutomorphismActionR8
universe v u w
variable {C : Type u} [Category.{v} C] {D : Type w} (X : D → C) [HasProduct X]

def automorphism (a : ∀d,CategoryTheory.Aut (X d)) : CategoryTheory.Aut (∏ᶜ X) where
  hom := Limits.Pi.map (fun d=>(a d).hom)
  inv := Limits.Pi.map (fun d=>(a d).inv)
  hom_inv_id := by
    rw [Limits.Pi.map_comp_map]
    have h : (fun d=>(a d).hom ≫ (a d).inv)=(fun d=>𝟙 (X d)) :=
      funext (fun d=>(a d).hom_inv_id)
    exact (congrArg (fun p=>Limits.Pi.map p) h).trans Limits.Pi.map_id
  inv_hom_id := by
    rw [Limits.Pi.map_comp_map]
    have h : (fun d=>(a d).inv ≫ (a d).hom)=(fun d=>𝟙 (X d)) :=
      funext (fun d=>(a d).inv_hom_id)
    exact (congrArg (fun p=>Limits.Pi.map p) h).trans Limits.Pi.map_id

theorem automorphism_projection (a : ∀d,CategoryTheory.Aut (X d)) (d : D) :
    (automorphism X a).hom ≫ Pi.π X d = Pi.π X d ≫ (a d).hom := by
  change Limits.Pi.map (fun d=>(a d).hom) ≫ Pi.π X d = _
  exact Limits.Pi.map_π _ _

variable {B : Type*} [Group B]
def action (a : ∀d,B →* CategoryTheory.Aut (X d)) : B →* CategoryTheory.Aut (∏ᶜ X) where
  toFun b := automorphism X (fun d=>a d b)
  map_one' := by
    apply CategoryTheory.Aut.ext
    change Limits.Pi.map (fun d=>(a d 1).hom)=𝟙 _
    simp only [map_one]
    change Limits.Pi.map (fun d=>𝟙 (X d))=𝟙 _
    exact Limits.Pi.map_id
  map_mul' b c := by
    apply CategoryTheory.Aut.ext
    change Limits.Pi.map (fun d=>(a d (b*c)).hom)=
      Limits.Pi.map (fun d=>(a d c).hom) ≫ Limits.Pi.map (fun d=>(a d b).hom)
    rw [Limits.Pi.map_comp_map]
    congr 1
    funext d
    rw [map_mul]
    rfl

theorem action_projection (a : ∀d,B →* CategoryTheory.Aut (X d)) (b : B) (d : D) :
    (action X a b).hom ≫ Pi.π X d=Pi.π X d ≫ (a d b).hom :=
  automorphism_projection X _ d

end Feit.FiniteProductAutomorphismActionR8
