import Feit.GroupSchemeProductNormalizerR8
import Feit.HomogeneousQuotientTranslationActionR8
import Feit.GroupSchemeTranslationNaturalityR8

/-! Literal coordinatewise translations on product homogeneous quotients.
Every comparison is equivariant by its actual quotient projection square;
this includes the quotient by the full intersection of product subgroups. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientProductTranslationsR8
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientTranslationsR8 HomogeneousQuotientDescentR8
open GroupSchemeProductNormalizerR8
variable (k D : Type) [Field k] [Fintype D]

private theorem translation_square
    {G₀ H₀ G₁ H₁ : Grp (Over (Spec (CommRingCat.of k)))}
    {i₀ : H₀ ⟶ G₀} {i₁ : H₁ ⟶ G₁}
    (P : QuotientData k G₀ H₀ i₀) (Q : QuotientData k G₁ H₁ i₁)
    (F : G₀ ⟶ G₁) (q : P.quotient ⟶ Q.quotient)
    (hq : P.quotientMap ≫ q=F.hom.hom ≫ Q.quotientMap)
    (a b : base k ⟶ G₀.X) (s : H₀ ⟶ H₀) (t : H₁ ⟶ H₁)
    (hs : Normalizes k (i:=i₀) b s)
    (ht : Normalizes k (i:=i₁) (b ≫ F.hom.hom) t) :
    translate k P a b s hs ≫ q = q ≫
      translate k Q (a ≫ F.hom.hom) (b ≫ F.hom.hom) t ht := by
  apply hom_ext k P Q.quotient
  rw [←Category.assoc,translate_fac,Category.assoc,hq,
    ←Category.assoc,GroupSchemeTranslationNaturalityR8.natural,
    Category.assoc,←translate_fac k Q (a ≫ F.hom.hom) (b ≫ F.hom.hom) t ht]
  rw [←Category.assoc,←Category.assoc,hq]

variable (G H : D → Grp (Over (Spec (CommRingCat.of k))))
variable (i : ∀d,H d ⟶ G d) (Q : ∀d,QuotientData k (G d) (H d) (i d))
variable {N M : Type*} [Group N] [Group M]
variable (a : N →* (base k ⟶ (∏ᶜ G).X)) (b : M →* (base k ⟶ (∏ᶜ G).X))
variable (s : ∀d,M → CategoryTheory.Aut (H d))
variable (hs : ∀d m,Normalizes k (i:=i d) (pointProjection k D G d (b m)) (s d m).hom)

def componentAction (d : D) : (N × M) →* CategoryTheory.Aut (Q d).quotient :=
  HomogeneousQuotientTranslationActionR8.action k (Q d)
    ((pointProjection k D G d).comp a) ((pointProjection k D G d).comp b) (s d) (hs d)

def coordinateAction : (N × M) →* CategoryTheory.Aut (∏ᶜ fun d=>(Q d).quotient) :=
  FiniteProductAutomorphismActionR8.action (fun d=>(Q d).quotient)
    (componentAction k D G H i Q a b s hs)

theorem coordinateAction_projection (x : N × M) (d : D) :
    (coordinateAction k D G H i Q a b s hs x).hom ≫ Pi.π (fun d=>(Q d).quotient) d =
      Pi.π (fun d=>(Q d).quotient) d ≫ (componentAction k D G H i Q a b s hs d x).hom :=
  FiniteProductAutomorphismActionR8.action_projection _ _ x d

variable {O : Grp (Over (Spec (CommRingCat.of k)))} {l : O ⟶ ∏ᶜ G}
variable (P : QuotientData k (∏ᶜ G) O l)
variable (v : M → CategoryTheory.Aut O)
variable (hv : ∀m,Normalizes k (i:=l) (b m) (v m).hom)

theorem comparison_equivariant
    (q : P.quotient ⟶ ∏ᶜ fun d=>(Q d).quotient)
    (hq : ∀d,P.quotientMap ≫ q ≫ Pi.π (fun d=>(Q d).quotient) d =
      (Pi.π G d).hom.hom ≫ (Q d).quotientMap) (x : N × M) :
    (HomogeneousQuotientTranslationActionR8.action k P a b v hv x).hom ≫ q =
      q ≫ (coordinateAction k D G H i Q a b s hs x).hom := by
  apply Pi.hom_ext
  intro d
  rw [Category.assoc,Category.assoc,coordinateAction_projection]
  rw [←Category.assoc q]
  exact translation_square k P (Q d) (Pi.π G d)
    (q ≫ Pi.π (fun d=>(Q d).quotient) d) (hq d)
    (a x.1) (b x.2) (v x.2).hom (s d x.2).hom (hv x.2) (hs d x.2)

theorem coordinateAction_on_lift (n : N) (m : M) (d : D)
    (T : Over (Spec (CommRingCat.of k))) (y : T ⟶ ∏ᶜ fun d=>(Q d).quotient)
    (g : T ⟶ (G d).X) (hy : y ≫ Pi.π (fun d=>(Q d).quotient) d = g ≫ (Q d).quotientMap) :
    (y ≫ (coordinateAction k D G H i Q a b s hs (n,m)).hom) ≫
        Pi.π (fun d=>(Q d).quotient) d =
      ((baseMap k T ≫ pointProjection k D G d (a n)) * g *
        (baseMap k T ≫ pointProjection k D G d (b m))⁻¹) ≫ (Q d).quotientMap := by
  rw [Category.assoc,coordinateAction_projection,←Category.assoc,hy]
  exact HomogeneousQuotientTranslationActionR8.action_point k (Q d)
    ((pointProjection k D G d).comp a) ((pointProjection k D G d).comp b)
    (s d) (hs d) n m T g

end Feit.HomogeneousQuotientProductTranslationsR8
