import Feit.HomogeneousLangProductCoordinatesR8
import Feit.HomogeneousLangProductTranslationDataR8

/-! The actual product Lang coordinate isomorphism intertwines the
literal N times M translations. Canonical quotient projection squares
prove the coordinate equivariance; both pullback projections identify the
resulting map with the literal coordinatewise translation lift. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousLangProductTranslationR8
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientFiniteProductR8 HomogeneousQuotientProductNaturalityR8
open HomogeneousQuotientIntersectionProductR8 HomogeneousQuotientIntersectionProductOrbitR8
open HomogeneousQuotientTranslationsR8 HomogeneousLangFiberR8
open GroupSchemeProductNormalizerR8 HomogeneousLangProductTranslationDataR8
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

variable {N M : Type*} [Group N] [Group M]
variable (a : N →* (base k ⟶ (∏ᶜ G).X)) (b : M →* (base k ⟶ (∏ᶜ G).X))
variable (cH : ∀d,M → CategoryTheory.Aut (H d)) (cJ : ∀d,M → CategoryTheory.Aut (J d))
variable (hcH : ∀d m,Normalizes k (i:=i d) (pointProjection k D G d (b m)) (cH d m).hom)
variable (hcJ : ∀d m,Normalizes k (i:=j d) (pointProjection k D G d (b m)) (cJ d m).hom)
variable (haF : ∀n d,pointProjection k D G (t d) (a n) ≫ (F d).hom.hom =
  pointProjection k D G d (a n))
variable (hbF : ∀m d,pointProjection k D G (t d) (b m) ≫ (F d).hom.hom =
  pointProjection k D G d (b m))

local notation "I₀" => (inclusion k D G H i)
local notation "J₀" => (inclusion k D G J j)
local notation "F₀" => (groupMap k D G G t F)
local notation "s₀" => (groupMap k D H J t s)
local notation "h₀" => (inclusion_square k D G H G J i j t F s hs)
local notation "orb" => (HomogeneousQuotientIntersectionMapR8.orbit k I₀ J₀ QG RG P)
local notation "horb" => (HomogeneousQuotientIntersectionMapR8.orbit_square k I₀ J₀ QG RG P)
local notation "cS" => (sourceRestriction k D H cH)
local notation "cT" => (targetRestriction k D J cJ)
local notation "hS" => (source_normalizes k D G H i b cH hcH)
local notation "hT" => (target_normalizes k D G J j b cJ hcJ)
local notation "hAF" => (fun n=>Iff.mpr (fixed_iff k D G t F (a n)) (haF n))
local notation "hBF" => (fun m=>Iff.mpr (fixed_iff k D G t F (b m)) (hbF m))
local notation "srcAction" => (HomogeneousLangTranslationActionR8.action k I₀ J₀ QG RG P orb horb F₀ s₀ h₀ a b cS cT hS hT hAF hBF)
local notation "srcOrbit" => (HomogeneousLangTranslationActionR8.intersectionAction k I₀ J₀ P a b cS cT hS hT)
local notation "srcQuotient" => (HomogeneousLangTranslationActionR8.quotientAction k I₀ QG a b cS hS)
local notation "coordQ" => (quotientAction k D G H i Q a b cH hcH)
local notation "coordT" => (orbitAction k D G H J i j T a b cH cJ hcH hcJ)
local notation "eOrb" => (intersectionIso k D G H J i j hi hj hft hqc haff T P S hProduct)
local notation "compQ" => (comparison k D G H i Q QG)
local notation "cOrb" => (coordinateOrbit k D G H J i j Q R T)
local notation "cGraph" => (HomogeneousLangProductCoordinatesR8.coordinateGraph k D G H J i j Q R t F s hs)
local notation "geom" => (HomogeneousLangProductCoordinatesR8.geometryIso k D G H J i j hi hj hft hqc haff hHft hHqc hJft hJqc Q R T QG RG P S hProduct t F s hs)

private theorem quotient_equivariant (x : N × M) :
    (srcQuotient x).hom ≫ compQ=compQ ≫ (coordQ x).hom :=
  quotient_comparison k D G H i Q a b cH hcH QG x

private theorem orbit_equivariant (x : N × M) :
    (srcOrbit x).hom ≫ (eOrb).hom=(eOrb).hom ≫ (coordT x).hom :=
  orbit_comparison k D G H J i j T a b cH cJ hcH hcJ P (eOrb).hom
    (intersectionIso_coordinate k D G H J i j hi hj hft hqc haff T P S hProduct) x

private theorem source_toOrbit (x : N × M) :
    (srcAction x).hom ≫ toOrbit k QG RG F₀ s₀ h₀ orb =
      toOrbit k QG RG F₀ s₀ h₀ orb ≫ (srcOrbit x).hom :=
  HomogeneousLangDiagramActionR8.action_toOrbit k QG RG F₀ s₀ h₀ orb
    srcQuotient srcOrbit (HomogeneousLangTranslationActionR8.productAction k I₀ J₀ QG RG a b cS cT hS hT)
    (HomogeneousLangTranslationActionR8.graph_square k I₀ J₀ QG RG F₀ s₀ h₀ a b cS cT hS hT hAF hBF)
    (HomogeneousLangTranslationActionR8.orbit_square k I₀ J₀ QG RG P orb horb a b cS cT hS hT) x

def action : (N × M) →* CategoryTheory.Aut (pullback cOrb cGraph) :=
  (CategoryTheory.Aut.autMulEquivOfIso geom).toMonoidHom.comp srcAction

theorem equivariant (x : N × M) :
    (srcAction x).hom ≫ (geom).hom = (geom).hom ≫
      (action k D G H J i j hi hj hft hqc haff hHft hHqc hJft hJqc Q R T QG RG P S hProduct t F s hs a b cH cJ hcH hcJ haF hbF x).hom := by
  change _ = (geom).hom ≫ ((geom).inv ≫ (srcAction x).hom ≫ (geom).hom)
  simp only [←Category.assoc,Iso.hom_inv_id,Category.id_comp]

local notation "act" => (action k D G H J i j hi hj hft hqc haff hHft hHqc hJft hJqc Q R T QG RG P S hProduct t F s hs a b cH cJ hcH hcJ haF hbF)

theorem action_first (x : N × M) :
    (act x).hom ≫ pullback.fst cOrb cGraph=pullback.fst cOrb cGraph ≫ (coordT x).hom := by
  have he := equivariant k D G H J i j hi hj hft hqc haff hHft hHqc hJft hJqc Q R T QG RG P S hProduct t F s hs a b cH cJ hcH hcJ haF hbF x
  have hp := HomogeneousLangProductCoordinatesR8.geometryIso_first k D G H J i j hi hj hft hqc haff hHft hHqc hJft hJqc Q R T QG RG P S hProduct t F s hs
  have hq := source_toOrbit k D G H J i j QG RG P t F s hs a b cH cJ hcH hcJ haF hbF x
  have hr := orbit_equivariant k D G H J i j hi hj hft hqc haff T P S hProduct a b cH cJ hcH hcJ x
  apply (cancel_epi (geom).hom).mp
  rw [←Category.assoc,←he,Category.assoc,hp,←Category.assoc,hq,Category.assoc,hr]
  rw [←Category.assoc (geom).hom,hp,Category.assoc]

theorem action_second (x : N × M) :
    (act x).hom ≫ pullback.snd cOrb cGraph=pullback.snd cOrb cGraph ≫ (coordQ x).hom := by
  have he := equivariant k D G H J i j hi hj hft hqc haff hHft hHqc hJft hJqc Q R T QG RG P S hProduct t F s hs a b cH cJ hcH hcJ haF hbF x
  have hp := HomogeneousLangProductCoordinatesR8.geometryIso_second k D G H J i j hi hj hft hqc haff hHft hHqc hJft hJqc Q R T QG RG P S hProduct t F s hs
  have hq := HomogeneousLangTranslationActionR8.action_toQuotient k I₀ J₀ QG RG P orb horb F₀ s₀ h₀ a b cS cT hS hT hAF hBF x
  have hr := quotient_equivariant k D G H i Q QG a b cH hcH x
  apply (cancel_epi (geom).hom).mp
  rw [←Category.assoc,←he,Category.assoc,hp,←Category.assoc,hq,Category.assoc,hr]
  rw [←Category.assoc (geom).hom,hp,Category.assoc]

include hi hj hft hqc haff hHft hHqc hJft hJqc QG RG P S hProduct haF hbF in
theorem coordinate_compatibility (x : N × M) :
    (pullback.fst cOrb cGraph ≫ (coordT x).hom) ≫ cOrb =
      (pullback.snd cOrb cGraph ≫ (coordQ x).hom) ≫ cGraph := by
  have hf := action_first k D G H J i j hi hj hft hqc haff hHft hHqc hJft hJqc Q R T QG RG P S hProduct t F s hs a b cH cJ hcH hcJ haF hbF x
  have hsnd := action_second k D G H J i j hi hj hft hqc haff hHft hHqc hJft hJqc Q R T QG RG P S hProduct t F s hs a b cH cJ hcH hcJ haF hbF x
  rw [←hf,←hsnd,Category.assoc,Category.assoc,pullback.condition]

theorem action_hom (x : N × M) : (act x).hom =
    pullback.lift (pullback.fst cOrb cGraph ≫ (coordT x).hom)
      (pullback.snd cOrb cGraph ≫ (coordQ x).hom)
      (coordinate_compatibility k D G H J i j hi hj hft hqc haff hHft hHqc hJft hJqc Q R T QG RG P S hProduct t F s hs a b cH cJ hcH hcJ haF hbF x) := by
  apply pullback.hom_ext
  · rw [action_first k D G H J i j hi hj hft hqc haff hHft hHqc hJft hJqc Q R T QG RG P S hProduct t F s hs a b cH cJ hcH hcJ haF hbF x,pullback.lift_fst]
  · rw [action_second k D G H J i j hi hj hft hqc haff hHft hHqc hJft hJqc Q R T QG RG P S hProduct t F s hs a b cH cJ hcH hcJ haF hbF x,pullback.lift_snd]

theorem quotient_coordinate_on_lift (n : N) (m : M) (d : D)
    (Z : Over (Spec (CommRingCat.of k))) (y : Z ⟶ pullback cOrb cGraph) (g : Z ⟶ (G d).X)
    (hy : (y ≫ pullback.snd cOrb cGraph) ≫ Pi.π (fun d=>(Q d).quotient) d = g ≫ (Q d).quotientMap) :
    ((y ≫ (act (n,m)).hom) ≫ pullback.snd cOrb cGraph) ≫ Pi.π (fun d=>(Q d).quotient) d =
      ((baseMap k Z ≫ pointProjection k D G d (a n)) * g *
        (baseMap k Z ≫ pointProjection k D G d (b m))⁻¹) ≫ (Q d).quotientMap := by
  rw [Category.assoc y,action_second k D G H J i j hi hj hft hqc haff hHft hHqc hJft hJqc Q R T QG RG P S hProduct t F s hs a b cH cJ hcH hcJ haF hbF (n,m),←Category.assoc y]
  exact HomogeneousQuotientProductTranslationsR8.coordinateAction_on_lift k D G H i Q a b cH hcH
    n m d Z (y ≫ pullback.snd cOrb cGraph) g hy

end Feit.HomogeneousLangProductTranslationR8
