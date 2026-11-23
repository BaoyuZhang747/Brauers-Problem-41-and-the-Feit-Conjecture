import Feit.FiniteProductAutomorphismActionR8
import Feit.HomogeneousQuotientProductNaturalityR8
import Feit.HomogeneousQuotientTranslationsR8

/-! Actual finite-product group points and normalization assembled from
literal component conjugations. The product fixed-point condition is
exactly the family of shifted coordinate fixed-point equations. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeProductNormalizerR8
open AlgebraicSchemeActionR8 HomogeneousQuotientTranslationsR8
open HomogeneousQuotientFiniteProductR8 HomogeneousQuotientProductNaturalityR8
variable (k D : Type) [Field k] [Fintype D]
variable (G : D → Grp (Over (Spec (CommRingCat.of k))))

theorem underlying_hom_ext {T : Over (Spec (CommRingCat.of k))}
    (f g : T ⟶ (∏ᶜ G).X)
    (h : ∀d,f ≫ (Pi.π G d).hom.hom=g ≫ (Pi.π G d).hom.hom) : f=g := by
  apply (cancel_mono (piComparison (Grp.forget (Over (Spec (CommRingCat.of k)))) G)).mp
  apply Pi.hom_ext
  intro d
  have hp : piComparison (Grp.forget (Over (Spec (CommRingCat.of k)))) G ≫
      Pi.π (fun d=>(G d).X) d = (Pi.π G d).hom.hom :=
    piComparison_comp_π (Grp.forget (Over (Spec (CommRingCat.of k)))) G d
  calc
    (f ≫ piComparison (Grp.forget (Over (Spec (CommRingCat.of k)))) G) ≫ Pi.π (fun d=>(G d).X) d =
        f ≫ (Pi.π G d).hom.hom :=
      (Category.assoc _ _ _).trans (congrArg (fun q=>f ≫ q) hp)
    _ = g ≫ (Pi.π G d).hom.hom := h d
    _ = (g ≫ piComparison (Grp.forget (Over (Spec (CommRingCat.of k)))) G) ≫ Pi.π (fun d=>(G d).X) d :=
      ((Category.assoc _ _ _).trans (congrArg (fun q=>g ≫ q) hp)).symm

def pointProjection (d : D) : (base k ⟶ (∏ᶜ G).X) →* (base k ⟶ (G d).X) where
  toFun x := x ≫ (Pi.π G d).hom.hom
  map_one' := MonObj.one_comp _
  map_mul' x y := MonObj.mul_comp x y _

variable (H : D → Grp (Over (Spec (CommRingCat.of k))))
variable (i : ∀d,H d ⟶ G d)
variable (b : base k ⟶ (∏ᶜ G).X) (s : ∀d,CategoryTheory.Aut (H d))
variable (hs : ∀d,Normalizes k (i:=i d) (pointProjection k D G d b) (s d).hom)

include hs in
theorem normalizes : Normalizes k (i:=inclusion k D G H i) b
    (FiniteProductAutomorphismActionR8.automorphism H s).hom := by
  apply underlying_hom_ext k D G
  intro d
  have hi : (inclusion k D G H i).hom.hom ≫ (Pi.π G d).hom.hom =
      (Pi.π H d).hom.hom ≫ (i d).hom.hom :=
    congrArg (fun f=>f.hom.hom) (inclusion_projection k D G H i d)
  have ha : (FiniteProductAutomorphismActionR8.automorphism H s).hom.hom.hom ≫
      (Pi.π H d).hom.hom = (Pi.π H d).hom.hom ≫ (s d).hom.hom.hom :=
    congrArg (fun f=>f.hom.hom)
      (FiniteProductAutomorphismActionR8.automorphism_projection H s d)
  change ((FiniteProductAutomorphismActionR8.automorphism H s).hom.hom.hom ≫
      (inclusion k D G H i).hom.hom) ≫ (Pi.π G d).hom.hom = _
  rw [Category.assoc,hi,←Category.assoc,ha]
  have hp := normalizes_point k (pointProjection k D G d b) (s d).hom (hs d)
    (∏ᶜ H).X (Pi.π H d).hom.hom
  simpa only [pointProjection,MonoidHom.coe_mk,OneHom.coe_mk,MonObj.mul_comp,
    GrpObj.inv_comp,Category.assoc,hi] using hp

variable (t : D → D) (F : ∀d,G (t d) ⟶ G d)

theorem fixed_iff (x : base k ⟶ (∏ᶜ G).X) :
    x ≫ (groupMap k D G G t F).hom.hom=x ↔
      ∀d,pointProjection k D G (t d) x ≫ (F d).hom.hom=pointProjection k D G d x := by
  have hf (d : D) : (groupMap k D G G t F).hom.hom ≫ (Pi.π G d).hom.hom =
      (Pi.π G (t d)).hom.hom ≫ (F d).hom.hom :=
    congrArg (fun f=>f.hom.hom) (groupMap_projection k D G G t F d)
  constructor
  · intro hx d
    have h := congrArg (fun f=>f ≫ (Pi.π G d).hom.hom) hx
    simpa only [Category.assoc,hf,pointProjection,MonoidHom.coe_mk,OneHom.coe_mk] using h
  · intro hx
    apply underlying_hom_ext k D G
    intro d
    simpa only [Category.assoc,hf,pointProjection,MonoidHom.coe_mk,OneHom.coe_mk] using hx d

end Feit.GroupSchemeProductNormalizerR8
