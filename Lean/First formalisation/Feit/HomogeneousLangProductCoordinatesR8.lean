import Feit.HomogeneousLangPullbackIsoR8
import Feit.HomogeneousQuotientIntersectionProductOrbitR8
import Feit.HomogeneousQuotientProductNaturalityR8

/-! Actual finite-product Lang geometry in quotient coordinates. The
full-intersection orbit and the index-shifted forward group map are the
constructed maps, so no orbit comparison or Lang-isomorphism premise is
introduced. Only the registered old finite-product quotient input is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousLangProductCoordinatesR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientFiniteProductR8
open HomogeneousQuotientProductNaturalityR8 HomogeneousQuotientIntersectionProductR8
open HomogeneousQuotientIntersectionProductOrbitR8
variable (k D : Type) [Field k] [Fintype D]
variable (G H J : D → Grp (Over (Spec (CommRingCat.of k))))
variable (i : ∀d,H d ⟶ G d) (j : ∀d,J d ⟶ G d)
variable (hi : ∀d,IsClosedImmersion (i d).hom.hom.left)
variable (hj : ∀d,IsClosedImmersion (j d).hom.hom.left)
variable (hft : ∀d,LocallyOfFiniteType (G d).X.hom)
variable (hqc : ∀d,QuasiCompact (G d).X.hom)
variable (haff : ∀d,IsAffine (G d).X.left)
variable (hHft : ∀d,LocallyOfFiniteType (H d).X.hom)
variable (hHqc : ∀d,QuasiCompact (H d).X.hom)
variable (hJft : ∀d,LocallyOfFiniteType (J d).X.hom)
variable (hJqc : ∀d,QuasiCompact (J d).X.hom)
variable (Q : ∀d,QuotientData k (G d) (H d) (i d))
variable (R : ∀d,QuotientData k (G d) (J d) (j d))
variable (T : ∀d,QuotientData k (G d) (pullback (i d) (j d))
    (pullback.fst (i d) (j d) ≫ i d))
variable (QG : QuotientData k (∏ᶜ G) (∏ᶜ H) (inclusion k D G H i))
variable (RG : QuotientData k (∏ᶜ G) (∏ᶜ J) (inclusion k D G J j))
variable (P : QuotientData k (∏ᶜ G)
    (pullback (inclusion k D G H i) (inclusion k D G J j))
    (pullback.fst (inclusion k D G H i) (inclusion k D G J j) ≫ inclusion k D G H i))
variable (S : QuotientData k (∏ᶜ G) (∏ᶜ fun d=>pullback (i d) (j d))
    (inclusion k D G (fun d=>pullback (i d) (j d))
      (fun d=>pullback.fst (i d) (j d) ≫ i d)))
variable (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
variable (t : D → D) (F : ∀d,G (t d) ⟶ G d) (s : ∀d,H (t d) ⟶ J d)
variable (hs : ∀d,i (t d) ≫ F d=s d ≫ j d)

def coordinateGraph : (∏ᶜ fun d=>(Q d).quotient) ⟶
    (∏ᶜ fun d=>(Q d).quotient) ⨯ (∏ᶜ fun d=>(R d).quotient) :=
  prod.lift (𝟙 _) (coordinateMap k D G H G J i j t F s hs Q R)

theorem graph_square :
    HomogeneousLangFiberR8.graphMap k QG RG (groupMap k D G G t F) (groupMap k D H J t s)
      (inclusion_square k D G H G J i j t F s hs) ≫
        prod.map (comparison k D G H i Q QG) (comparison k D G J j R RG)=
      comparison k D G H i Q QG ≫ coordinateGraph k D G H J i j Q R t F s hs := by
  apply prod.hom_ext
  · simp only [HomogeneousLangFiberR8.graphMap,coordinateGraph,Category.assoc,
      prod.map_fst,prod.lift_fst_assoc,prod.lift_fst,Category.id_comp,Category.comp_id]
  · simp only [HomogeneousLangFiberR8.graphMap,coordinateGraph,Category.assoc,
      prod.map_snd,prod.lift_snd_assoc,prod.lift_snd]
    exact comparison_natural k D G H G J i j t F s hs Q R QG RG

def pullbackIso :
    pullback (HomogeneousQuotientIntersectionMapR8.orbit k
      (inclusion k D G H i) (inclusion k D G J j) QG RG P)
      (HomogeneousLangFiberR8.graphMap k QG RG (groupMap k D G G t F) (groupMap k D H J t s)
        (inclusion_square k D G H G J i j t F s hs)) ≅
    pullback (coordinateOrbit k D G H J i j Q R T) (coordinateGraph k D G H J i j Q R t F s hs) := by
  letI := hProduct D inferInstance G H i hft hqc haff hHft hHqc hi Q QG
  letI := hProduct D inferInstance G J j hft hqc haff hJft hJqc hj R RG
  exact asIso (pullback.map _ _ _ _
    (intersectionIso k D G H J i j hi hj hft hqc haff T P S hProduct).hom
    (comparison k D G H i Q QG)
    (prod.map (comparison k D G H i Q QG) (comparison k D G J j R RG))
    (comparison_orbit k D G H J i j hi hj hft hqc haff Q R T QG RG P S hProduct).symm
    (graph_square k D G H J i j Q R QG RG t F s hs))

def geometryIso :
    HomogeneousLangFiberR8.locus k QG RG (groupMap k D G G t F) (groupMap k D H J t s)
      (inclusion_square k D G H G J i j t F s hs)
      (HomogeneousQuotientIntersectionMapR8.orbit k
        (inclusion k D G H i) (inclusion k D G J j) QG RG P) ≅
    pullback (coordinateOrbit k D G H J i j Q R T) (coordinateGraph k D G H J i j Q R t F s hs) :=
  HomogeneousLangPullbackIsoR8.comparison k QG RG _ _ _ _ ≪≫
    pullbackIso k D G H J i j hi hj hft hqc haff hHft hHqc hJft hJqc Q R T QG RG P S hProduct t F s hs

theorem geometryIso_first :
    (geometryIso k D G H J i j hi hj hft hqc haff hHft hHqc hJft hJqc Q R T QG RG P S hProduct t F s hs).hom ≫
      pullback.fst (coordinateOrbit k D G H J i j Q R T) (coordinateGraph k D G H J i j Q R t F s hs)=
    HomogeneousLangFiberR8.toOrbit k QG RG _ _ _ _ ≫
      (intersectionIso k D G H J i j hi hj hft hqc haff T P S hProduct).hom := by
  simp only [geometryIso,Iso.trans_hom,Category.assoc,pullbackIso,asIso_hom,
    pullback.map,pullback.lift_fst]
  rw [←Category.assoc,HomogeneousLangPullbackIsoR8.comparison_first]

theorem geometryIso_second :
    (geometryIso k D G H J i j hi hj hft hqc haff hHft hHqc hJft hJqc Q R T QG RG P S hProduct t F s hs).hom ≫
      pullback.snd (coordinateOrbit k D G H J i j Q R T) (coordinateGraph k D G H J i j Q R t F s hs)=
    HomogeneousLangFiberR8.toQuotient k QG RG _ _ _ _ ≫ comparison k D G H i Q QG := by
  simp only [geometryIso,Iso.trans_hom,Category.assoc,pullbackIso,asIso_hom,
    pullback.map,pullback.lift_snd]
  rw [←Category.assoc,HomogeneousLangPullbackIsoR8.comparison_second]

end Feit.HomogeneousLangProductCoordinatesR8
