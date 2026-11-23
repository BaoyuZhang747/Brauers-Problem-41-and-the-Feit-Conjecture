import Feit.GroupSchemeImageAutomorphismR8
import Feit.GroupSchemeTranslationNaturalityR8
import Feit.HomogeneousQuotientTranslationsR8

/-! Actual rational-point conjugation and its transport to a full schematic
image. The source subgroup is normalized by b; its image under any actual
group-scheme morphism F is normalized by F(b). Every square is a scheme
square. No inverse to F or density of field points is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeImageNormalizerR8
open AlgebraicSchemeActionR8 AlgebraicSchemeOrbitMapR8 HomogeneousQuotientTranslationsR8
universe u
variable (k : Type u) [Field k]

section Inner
variable (G : Grp (Over (Spec (CommRingCat.of k))))

def conjugationIso (b : base k ⟶ G.X) : yonedaGrp.obj G ≅ yonedaGrp.obj G :=
  NatIso.ofComponents
    (fun T => (MulAut.conj (baseMap k (unop T) ≫ b)).toGrpIso)
    (fun {T S} f => by
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      intro x
      change unop T ⟶ G.X at x
      change (baseMap k (unop S) ≫ b) * (f.unop ≫ x) *
        (baseMap k (unop S) ≫ b)⁻¹ =
        f.unop ≫ ((baseMap k (unop T) ≫ b) * x * (baseMap k (unop T) ≫ b)⁻¹)
      simp only [MonObj.comp_mul,GrpObj.comp_inv,baseMap_natural_assoc])

def innerIso (b : base k ⟶ G.X) : Aut G :=
  (yonedaGrpFullyFaithful (C := Over (Spec (CommRingCat.of k)))).preimageIso
    (conjugationIso k G b)

theorem inner_point (b : base k ⟶ G.X) (T : Over (Spec (CommRingCat.of k)))
    (x : T ⟶ G.X) :
    x ≫ (innerIso k G b).hom.hom.hom =
      (baseMap k T ≫ b) * x * (baseMap k T ≫ b)⁻¹ := by
  have h := (yonedaGrpFullyFaithful (C := Over (Spec (CommRingCat.of k)))).map_preimage
    (conjugationIso k G b).hom
  have hh := congrArg (fun a : yonedaGrp.obj G ⟶ yonedaGrp.obj G =>
    (a.app (op T)).hom x) h
  exact hh

theorem inner_translation (b : base k ⟶ G.X) :
    (innerIso k G b).hom.hom.hom=SchemeGroupTranslationsR8.translate k G b b := by
  have h := inner_point k G b G.X (𝟙 G.X)
  exact (Category.id_comp _).symm.trans h

def innerHom : (base k ⟶ G.X) →* Aut G where
  toFun := innerIso k G
  map_one' := by
    apply Iso.ext
    apply Grp.hom_ext
    change (innerIso k G 1).hom.hom.hom=𝟙 G.X
    rw [inner_translation,SchemeGroupTranslationsR8.translate_one]
  map_mul' x y := by
    apply Iso.ext
    apply Grp.hom_ext
    change (innerIso k G (x*y)).hom.hom.hom=
      (innerIso k G y).hom.hom.hom ≫ (innerIso k G x).hom.hom.hom
    rw [inner_translation,inner_translation,inner_translation]
    exact (SchemeGroupTranslationsR8.translate_comp k G y y x x).symm
end Inner

variable {G G' U V : Grp (Over (Spec (CommRingCat.of k)))}

theorem inner_natural (F : G ⟶ G') (b : base k ⟶ G.X) :
    (innerHom k G b).hom ≫ F=F ≫ (innerHom k G' (b ≫ F.hom.hom)).hom := by
  apply Grp.hom_ext
  change (innerIso k G b).hom.hom.hom ≫ F.hom.hom=
    F.hom.hom ≫ (innerIso k G' (b ≫ F.hom.hom)).hom.hom.hom
  rw [inner_translation,inner_translation]
  exact GroupSchemeTranslationNaturalityR8.natural k F b b

theorem normalizes_iff_square (i : U ⟶ G) (b : base k ⟶ G.X) (s : Aut U) :
    Normalizes k (i:=i) b s.hom ↔ i ≫ (innerHom k G b).hom=s.hom ≫ i := by
  constructor
  · intro hs
    apply Grp.hom_ext
    exact (inner_point k G b U.X i.hom.hom).trans hs.symm
  · intro hs
    have h := congrArg (fun f : U ⟶ G => f.hom.hom) hs
    exact h.symm.trans (inner_point k G b U.X i.hom.hom)

variable (i : U ⟶ G) (j : V ⟶ G') (F : G ⟶ G')
variable [IsClosedImmersion j.hom.hom.left]
variable (hImage : (i ≫ F).hom.hom.left.ker=j.hom.hom.left.ker)
variable {M : Type*} [Group M] (b : M →* (base k ⟶ G.X)) (s : M → Aut U)
variable (hs : ∀m,Normalizes k (i:=i) (b m) (s m).hom)

def pushedPoints : M →* (base k ⟶ G'.X) where
  toFun m := b m ≫ F.hom.hom
  map_one' := by rw [map_one]; exact MonObj.one_comp _
  map_mul' m n := by rw [map_mul]; exact MonObj.mul_comp _ _ _

include hs in
private theorem composite_square (m : M) :
    (i ≫ F) ≫ (innerHom k G' (b m ≫ F.hom.hom)).hom =
      (s m).hom ≫ (i ≫ F) := by
  rw [Category.assoc,←inner_natural,←Category.assoc,
    (normalizes_iff_square k i (b m) (s m)).mp (hs m),Category.assoc]

def action : M →* Aut V :=
  GroupSchemeImageAutomorphismR8.action k (i ≫ F) j hImage
    ((innerHom k G').comp (pushedPoints k F b)) s
    (composite_square k i F b s hs)

theorem normalizes (m : M) :
    Normalizes k (i:=j) (b m ≫ F.hom.hom) (action k i j F hImage b s hs m).hom := by
  apply (normalizes_iff_square k j (b m ≫ F.hom.hom) _).mpr
  exact GroupSchemeImageAutomorphismR8.action_square k (i ≫ F) j hImage
    ((innerHom k G').comp (pushedPoints k F b)) s
    (composite_square k i F b s hs) m

theorem normalizes_point (m : M) (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ V.X) :
    (x ≫ (action k i j F hImage b s hs m).hom.hom.hom) ≫ j.hom.hom =
      (baseMap k T ≫ b m ≫ F.hom.hom) * (x ≫ j.hom.hom) *
        (baseMap k T ≫ b m ≫ F.hom.hom)⁻¹ :=
  HomogeneousQuotientTranslationsR8.normalizes_point k _ _
    (normalizes k i j F hImage b s hs m) T x

end Feit.GroupSchemeImageNormalizerR8
