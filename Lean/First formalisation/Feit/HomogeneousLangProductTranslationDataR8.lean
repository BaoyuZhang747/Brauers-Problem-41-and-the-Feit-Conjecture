import Feit.HomogeneousQuotientProductTranslationsR8
import Feit.HomogeneousLangTranslationActionR8

/-! Product and component normalization and translation data on the
actual three quotient objects. The intersection action is derived from
the full group pullback; no component equivariance is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousLangProductTranslationDataR8
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientTranslationsR8 HomogeneousQuotientFiniteProductR8
open GroupSchemeProductNormalizerR8
variable (k D : Type) [Field k] [Fintype D]
variable (G H J : D → Grp (Over (Spec (CommRingCat.of k))))
variable (i : ∀d,H d ⟶ G d) (j : ∀d,J d ⟶ G d)
variable (Q : ∀d,QuotientData k (G d) (H d) (i d))
variable (R : ∀d,QuotientData k (G d) (J d) (j d))
variable (T : ∀d,QuotientData k (G d) (pullback (i d) (j d))
  (pullback.fst (i d) (j d) ≫ i d))
variable {N M : Type*} [Group N] [Group M]
variable (a : N →* (base k ⟶ (∏ᶜ G).X)) (b : M →* (base k ⟶ (∏ᶜ G).X))
variable (s : ∀d,M → CategoryTheory.Aut (H d)) (v : ∀d,M → CategoryTheory.Aut (J d))
variable (hs : ∀d m,Normalizes k (i:=i d) (pointProjection k D G d (b m)) (s d m).hom)
variable (hv : ∀d m,Normalizes k (i:=j d) (pointProjection k D G d (b m)) (v d m).hom)

def sourceRestriction (m : M) : CategoryTheory.Aut (∏ᶜ H) :=
  FiniteProductAutomorphismActionR8.automorphism H (fun d=>s d m)
def targetRestriction (m : M) : CategoryTheory.Aut (∏ᶜ J) :=
  FiniteProductAutomorphismActionR8.automorphism J (fun d=>v d m)

include hs in
theorem source_normalizes (m : M) : Normalizes k (i:=inclusion k D G H i) (b m)
    (sourceRestriction k D H s m).hom :=
  GroupSchemeProductNormalizerR8.normalizes k D G H i (b m) (fun d=>s d m) (fun d=>hs d m)

include hv in
theorem target_normalizes (m : M) : Normalizes k (i:=inclusion k D G J j) (b m)
    (targetRestriction k D J v m).hom :=
  GroupSchemeProductNormalizerR8.normalizes k D G J j (b m) (fun d=>v d m) (fun d=>hv d m)

def intersectionRestriction (d : D) (m : M) : CategoryTheory.Aut (pullback (i d) (j d)) :=
  GroupSchemeIntersectionNormalizerR8.automorphism k (i d) (j d)
    (pointProjection k D G d (b m)) (s d m) (v d m) (hs d m) (hv d m)

theorem intersection_normalizes (d : D) (m : M) : Normalizes k
    (i:=pullback.fst (i d) (j d) ≫ i d) (pointProjection k D G d (b m))
    (intersectionRestriction k D G H J i j b s v hs hv d m).hom :=
  GroupSchemeIntersectionNormalizerR8.automorphism_normalizes k (i d) (j d)
    (pointProjection k D G d (b m)) (s d m) (v d m) (hs d m) (hv d m)

def quotientAction : (N × M) →* CategoryTheory.Aut (∏ᶜ fun d=>(Q d).quotient) :=
  HomogeneousQuotientProductTranslationsR8.coordinateAction k D G H i Q a b s hs

def targetAction : (N × M) →* CategoryTheory.Aut (∏ᶜ fun d=>(R d).quotient) :=
  HomogeneousQuotientProductTranslationsR8.coordinateAction k D G J j R a b v hv

def orbitAction : (N × M) →* CategoryTheory.Aut (∏ᶜ fun d=>(T d).quotient) :=
  HomogeneousQuotientProductTranslationsR8.coordinateAction k D G
    (fun d=>pullback (i d) (j d)) (fun d=>pullback.fst (i d) (j d) ≫ i d) T a b
    (intersectionRestriction k D G H J i j b s v hs hv)
    (intersection_normalizes k D G H J i j b s v hs hv)

theorem quotient_comparison
    (QG : QuotientData k (∏ᶜ G) (∏ᶜ H) (inclusion k D G H i)) (x : N × M) :
    (HomogeneousQuotientTranslationActionR8.action k QG a b
      (sourceRestriction k D H s) (source_normalizes k D G H i b s hs) x).hom ≫
        comparison k D G H i Q QG =
    comparison k D G H i Q QG ≫ (quotientAction k D G H i Q a b s hs x).hom :=
  HomogeneousQuotientProductTranslationsR8.comparison_equivariant k D G H i Q a b s hs
    QG (sourceRestriction k D H s) (source_normalizes k D G H i b s hs)
    (comparison k D G H i Q QG) (fun d=>by rw [comparison_projection,projection_square]) x

theorem orbit_comparison
    (P : QuotientData k (∏ᶜ G)
      (GroupSchemeIntersectionR8.group k (inclusion k D G H i) (inclusion k D G J j))
      (GroupSchemeIntersectionR8.inclusion k (inclusion k D G H i) (inclusion k D G J j)))
    (q : P.quotient ⟶ ∏ᶜ fun d=>(T d).quotient)
    (hq : ∀d,P.quotientMap ≫ q ≫ Pi.π (fun d=>(T d).quotient) d =
      (Pi.π G d).hom.hom ≫ (T d).quotientMap) (x : N × M) :
    (HomogeneousLangTranslationActionR8.intersectionAction k
      (inclusion k D G H i) (inclusion k D G J j) P a b
      (sourceRestriction k D H s) (targetRestriction k D J v)
      (source_normalizes k D G H i b s hs) (target_normalizes k D G J j b v hv) x).hom ≫ q =
    q ≫ (orbitAction k D G H J i j T a b s v hs hv x).hom :=
  HomogeneousQuotientProductTranslationsR8.comparison_equivariant k D G
    (fun d=>pullback (i d) (j d)) (fun d=>pullback.fst (i d) (j d) ≫ i d) T a b
    (intersectionRestriction k D G H J i j b s v hs hv)
    (intersection_normalizes k D G H J i j b s v hs hv)
    P (fun m=>GroupSchemeIntersectionNormalizerR8.automorphism k
      (inclusion k D G H i) (inclusion k D G J j) (b m)
      (sourceRestriction k D H s m) (targetRestriction k D J v m)
      (source_normalizes k D G H i b s hs m) (target_normalizes k D G J j b v hv m))
    (fun m=>GroupSchemeIntersectionNormalizerR8.automorphism_normalizes k
      (inclusion k D G H i) (inclusion k D G J j) (b m)
      (sourceRestriction k D H s m) (targetRestriction k D J v m)
      (source_normalizes k D G H i b s hs m) (target_normalizes k D G J j b v hv m)) q hq x

end Feit.HomogeneousLangProductTranslationDataR8
