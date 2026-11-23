import Feit.HomogeneousSkewLangProductR8
import Feit.HomogeneousLangProductTranslationR8

/-! Actual N times M equivariance of the full skew-to-original Lang
reduction. The tuple embeddings are the literal forward-power diagonal,
with coordinate zero recovering each original point. Their skew fixedness
is derived from the original fixedness and the actual word relation.
Canonical quotient squares, not an equivariance premise, identify both
projections of the reduction with the original translations. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousSkewLangTranslationR8
local instance overFiniteLimits (k : Type) [Field k] : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientTranslationsR8 HomogeneousQuotientDescentR8
open GroupSchemeProductNormalizerR8 HomogeneousLangFiberR8
open HomogeneousQuotientFiniteProductR8 HomogeneousQuotientProductNaturalityR8
open HomogeneousQuotientSkewWordR8 HomogeneousQuotientSkewOrbitR8
open HomogeneousQuotientSkewOrbitCoordinatesR8 HomogeneousQuotientIntersectionProductR8

section PointTuples
variable (k : Type) [Field k] (r : ℕ)
variable (G : Grp (Over (Spec (CommRingCat.of k)))) (psi : End G)

def pointTuple : (base k ⟶ G.X) →* (base k ⟶ (∏ᶜ fun _ : Fin (r+1)=>G).X) where
  toFun x := x ≫ (CyclicEndomorphismFixedR8.diagonal G psi (r+1)).hom.hom
  map_one' := MonObj.one_comp _
  map_mul' x y := MonObj.mul_comp x y _

theorem pointTuple_coordinate (x : base k ⟶ G.X) (d : Fin (r+1)) :
    pointProjection k (Fin (r+1)) (fun _=>G) d (pointTuple k r G psi x) =
      x ≫ (psi^d.val : End G).hom.hom := by
  change (x ≫ (CyclicEndomorphismFixedR8.diagonal G psi (r+1)).hom.hom) ≫
    (Pi.π (fun _ : Fin (r+1)=>G) d).hom.hom = _
  rw [Category.assoc]
  exact congrArg (fun f=>x ≫ f.hom.hom)
    (CyclicEndomorphismFixedR8.diagonal_projection G psi (r+1) d)

theorem pointTuple_zero (x : base k ⟶ G.X) :
    pointProjection k (Fin (r+1)) (fun _=>G) 0 (pointTuple k r G psi x)=x := by
  rw [pointTuple_coordinate]
  simp only [Fin.val_zero,pow_zero,End.one_def]
  change x ≫ 𝟙 G.X=x
  exact Category.comp_id x

theorem pointTuple_injective : Function.Injective (pointTuple k r G psi) := by
  intro x y h
  have hh := congrArg (pointProjection k (Fin (r+1)) (fun _=>G) 0) h
  simpa only [pointTuple_zero] using hh

variable (sigma : Aut G) (F : End G)
variable (hpower : (psi^(r+1) : End G)=F ≫ sigma.hom)

include hpower in
theorem pointTuple_fixed_coordinates (x : base k ⟶ G.X) (hx : x ≫ F.hom.hom=x)
    (d : Fin (r+1)) :
    pointProjection k (Fin (r+1)) (fun _=>G) (predecessor r d) (pointTuple k r G psi x) ≫
      (ambientStep k r G sigma psi d).hom.hom =
    pointProjection k (Fin (r+1)) (fun _=>G) d (pointTuple k r G psi x) := by
  refine Fin.cases ?_ (fun a=>?_) d
  · have hw0 : (psi^r : End G) ≫ psi=(psi^(r+1) : End G) := by
      rw [pow_succ',End.mul_def]
    have hw : (psi^r : End G) ≫ psi ≫ sigma.inv=F := by
      rw [←Category.assoc,hw0,hpower]
      simp only [Category.assoc,sigma.hom_inv_id,Category.comp_id]
    have hp := congrArg (fun f : G ⟶ G=>x ≫ f.hom.hom) hw
    simp only [predecessor,ambientStep,Fin.cases_zero,pointTuple_coordinate,
      Fin.val_last,Fin.val_zero,pow_zero,End.one_def]
    change (x ≫ (psi^r : End G).hom.hom) ≫
      (psi.hom.hom ≫ sigma.inv.hom.hom)=x ≫ 𝟙 G.X
    rw [Category.comp_id,Category.assoc]
    change x ≫ (psi^r : End G).hom.hom ≫ psi.hom.hom ≫ sigma.inv.hom.hom=
      x ≫ F.hom.hom at hp
    exact hp.trans hx
  · simp only [predecessor,ambientStep,Fin.cases_succ,pointTuple_coordinate,
      Fin.val_castSucc,Fin.val_succ,pow_succ',End.mul_def]
    change (x ≫ (psi^a.val : End G).hom.hom) ≫ psi.hom.hom=
      x ≫ ((psi^a.val : End G).hom.hom ≫ psi.hom.hom)
    exact Category.assoc _ _ _

include hpower in
theorem pointTuple_fixed (x : base k ⟶ G.X) (hx : x ≫ F.hom.hom=x) :
    pointTuple k r G psi x ≫
      (groupMap k (Fin (r+1)) (fun _=>G) (fun _=>G) (predecessor r)
        (ambientStep k r G sigma psi)).hom.hom = pointTuple k r G psi x :=
  (fixed_iff k (Fin (r+1)) (fun _=>G) (predecessor r)
    (ambientStep k r G sigma psi) (pointTuple k r G psi x)).mpr
      (pointTuple_fixed_coordinates k r G psi sigma F hpower x hx)
end PointTuples

private theorem projection_translation (k : Type) [Field k]
    {G H G' H' : Grp (Over (Spec (CommRingCat.of k)))}
    {i : H ⟶ G} {i' : H' ⟶ G'}
    (P : QuotientData k G H i) (Q : QuotientData k G' H' i')
    (f : G ⟶ G') (q : P.quotient ⟶ Q.quotient)
    (hq : P.quotientMap ≫ q=f.hom.hom ≫ Q.quotientMap)
    (a b : base k ⟶ G.X) (a' b' : base k ⟶ G'.X)
    (ha : a ≫ f.hom.hom=a') (hb : b ≫ f.hom.hom=b')
    (s : H ⟶ H) (t : H' ⟶ H')
    (hs : Normalizes k (i:=i) b s) (ht : Normalizes k (i:=i') b' t) :
    translate k P a b s hs ≫ q=q ≫ translate k Q a' b' t ht := by
  apply hom_ext k P Q.quotient
  rw [←Category.assoc,translate_fac,Category.assoc,hq,
    ←Category.assoc,GroupSchemeTranslationNaturalityR8.natural,ha,hb,
    Category.assoc,←translate_fac k Q a' b' t ht]
  rw [←Category.assoc,←Category.assoc,hq]

private theorem projection_intertwines {C : Type*} [Category C]
    {X Y Z W : C} (f : X ⟶ Y) (p : Y ⟶ Z) (q : X ⟶ W) (v : W ⟶ Z)
    (a : X ⟶ X) (b : Y ⟶ Y) (c : W ⟶ W) (d : Z ⟶ Z)
    (hf : f ≫ p=q ≫ v) (ha : a ≫ q=q ≫ c)
    (hb : b ≫ p=p ≫ d) (hv : c ≫ v=v ≫ d) :
    (a ≫ f) ≫ p=(f ≫ b) ≫ p := by
  rw [Category.assoc,hf,←Category.assoc,ha,Category.assoc,hv,
    ←Category.assoc q,←hf,Category.assoc,←hb,←Category.assoc]

section Reduction
variable (k : Type) [Field k] (r : ℕ)
variable (G : Grp (Over (Spec (CommRingCat.of k))))
variable (H : Fin (r+1) → Grp (Over (Spec (CommRingCat.of k))))
variable (J0 : Grp (Over (Spec (CommRingCat.of k))))
variable (i : ∀d,H d ⟶ G) (j0 : J0 ⟶ G)
variable (hi : ∀d,IsClosedImmersion (i d).hom.hom.left)
variable (hj0 : IsClosedImmersion j0.hom.hom.left)
variable (hft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
variable (haff : IsAffine G.X.left)
variable (hHft : ∀d,LocallyOfFiniteType (H d).X.hom)
variable (hHqc : ∀d,QuasiCompact (H d).X.hom)
variable (hJ0ft : LocallyOfFiniteType J0.X.hom) (hJ0qc : QuasiCompact J0.X.hom)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
variable (Q : ∀d,QuotientData k G (H d) (i d))
variable (R0 : QuotientData k G J0 j0)
variable (sigma : Aut G) (psi : End G)
variable (s0 : H (Fin.last r) ⟶ J0) (ss : ∀d : Fin r,H d.castSucc ⟶ H d.succ)
variable (h0 : i (Fin.last r) ≫ (psi ≫ sigma.inv)=s0 ≫ j0)
variable (hs : ∀d : Fin r,i d.castSucc ≫ psi=ss d ≫ i d.succ)
variable (F : End G) (sF : H 0 ⟶ J0) (hF : i 0 ≫ F=sF ≫ j0)
variable (hpower : (psi^(r+1) : End G)=F ≫ sigma.hom)
local notation "Gs" => (fun _ : Fin (r+1)=>G)
local notation "Js" => targetGroup k r H J0
local notation "js" => targetInclusion k r G H J0 i j0
local notation "Tq" => factorQuotient k r G H J0 i j0 hi hj0 hft hqc haff hQuotient
local notation "Rq" => targetQuotient k r G H J0 i j0 Q R0
local notation "Orbit0" => initialOrbit k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0
local notation "inclH" => inclusion k (Fin (r+1)) Gs H i
local notation "inclJ" => inclusion k (Fin (r+1)) Gs Js js
local notation "Skew" => groupMap k (Fin (r+1)) Gs Gs (predecessor r) (ambientStep k r G sigma psi)
local notation "SkewH" => groupMap k (Fin (r+1)) H Js (predecessor r) (subgroupStep k r H J0 s0 ss)
local notation "Square" => inclusion_square k (Fin (r+1)) Gs H Gs Js i js (predecessor r) (ambientStep k r G sigma psi) (subgroupStep k r H J0 s0 ss) (step_square k r G H J0 i j0 sigma psi s0 ss h0 hs)
variable (QG : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>G)) (∏ᶜ H) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) H i))
variable (RG : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>G)) (∏ᶜ (targetGroup k r H J0)) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) (targetGroup k r H J0) (targetInclusion k r G H J0 i j0)))
variable (P : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>G)) (pullback (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) H i) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) (targetGroup k r H J0) (targetInclusion k r G H J0 i j0))) (pullback.fst (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) H i) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) (targetGroup k r H J0) (targetInclusion k r G H J0 i j0)) ≫ (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) H i)))
variable (S : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>G)) (∏ᶜ fun d=>pullback (i d) ((targetInclusion k r G H J0 i j0) d))
  (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>G) (fun d=>pullback (i d) ((targetInclusion k r G H J0 i j0) d))
    (fun d=>pullback.fst (i d) ((targetInclusion k r G H J0 i j0) d) ≫ i d)))
variable (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
variable {N M : Type*} [Group N] [Group M]
variable (a : N →* (base k ⟶ G.X)) (b : M →* (base k ⟶ G.X))
variable (ha : ∀n,a n ≫ F.hom.hom=a n) (hb : ∀m,b m ≫ F.hom.hom=b m)
variable (cH : ∀d,M → Aut (H d)) (c0 : M → Aut J0)
variable (hcH : ∀d m,Normalizes k (i:=i d) (b m ≫ (psi^d.val : End G).hom.hom) (cH d m).hom)
variable (hc0 : ∀m,Normalizes k (i:=j0) (b m) (c0 m).hom)

local notation "aa" => MonoidHom.comp (pointTuple k r G psi) a
local notation "bb" => MonoidHom.comp (pointTuple k r G psi) b

def targetRestriction (d : Fin (r+1)) (m : M) : Aut (Js d) :=
  Fin.cases (c0 m) (fun q=>cH q.succ m) d

include hcH in
theorem component_normalizes (d : Fin (r+1)) (m : M) :
    Normalizes k (i:=i d) (pointProjection k (Fin (r+1)) Gs d (bb m)) (cH d m).hom := by
  change Normalizes k (i:=i d) (pointProjection k (Fin (r+1)) Gs d (pointTuple k r G psi (b m))) _
  rw [pointTuple_coordinate]
  exact hcH d m

include hcH hc0 in
theorem target_normalizes (d : Fin (r+1)) (m : M) :
    Normalizes k (i:=js d) (pointProjection k (Fin (r+1)) Gs d (bb m))
      (targetRestriction k r H J0 cH c0 d m).hom := by
  refine Fin.cases ?_ (fun q=>?_) d
  · change Normalizes k (i:=j0) (pointProjection k (Fin (r+1)) Gs 0 (pointTuple k r G psi (b m))) (c0 m).hom
    rw [pointTuple_zero]
    exact hc0 m
  · exact component_normalizes k r G H i psi b cH hcH _ m

include hcH in
theorem original_normalizes (m : M) : Normalizes k (i:=i 0) (b m) (cH 0 m).hom := by
  have h := hcH 0 m
  simp only [Fin.val_zero,pow_zero,End.one_def] at h
  change Normalizes k (i:=i 0) (b m ≫ 𝟙 G.X) (cH 0 m).hom at h
  simpa only [Category.comp_id] using h

local notation "cc" => targetRestriction k r H J0 cH c0
local notation "ch" => component_normalizes k r G H i psi b cH hcH
local notation "cj" => target_normalizes k r G H J0 i j0 psi b cH c0 hcH hc0
local notation "cs" => HomogeneousLangProductTranslationDataR8.sourceRestriction k (Fin (r+1)) H cH
local notation "ct" => HomogeneousLangProductTranslationDataR8.targetRestriction k (Fin (r+1)) Js cc
local notation "hcs" => HomogeneousLangProductTranslationDataR8.source_normalizes k (Fin (r+1)) Gs H i bb cH ch
local notation "hct" => HomogeneousLangProductTranslationDataR8.target_normalizes k (Fin (r+1)) Gs Js js bb cc cj
local notation "hcn" => original_normalizes k r G H i psi b cH hcH
local notation "haT" => (fun n=>pointTuple_fixed k r G psi sigma F hpower (a n) (ha n))
local notation "hbT" => (fun m=>pointTuple_fixed k r G psi sigma F hpower (b m) (hb m))
local notation "Orbit" => HomogeneousQuotientIntersectionMapR8.orbit k inclH inclJ QG RG P
local notation "OrbitSquare" => HomogeneousQuotientIntersectionMapR8.orbit_square k inclH inclJ QG RG P
local notation "OriginalSquare" => HomogeneousQuotientIntersectionMapR8.orbit_square k (i 0) j0 (Q 0) R0 (Tq 0)

def productAction : (N × M) →* Aut (locus k QG RG Skew SkewH Square Orbit) :=
  HomogeneousLangTranslationActionR8.action k inclH inclJ QG RG P Orbit OrbitSquare
    Skew SkewH Square aa bb cs ct hcs hct haT hbT

def originalAction : (N × M) →* Aut (locus k (Q 0) R0 F sF hF Orbit0) :=
  HomogeneousLangTranslationActionR8.action k (i 0) j0 (Q 0) R0 (Tq 0) Orbit0 OriginalSquare
    F sF hF a b (cH 0) c0 hcn hc0 ha hb

local notation "pa" => productAction k r G H J0 i j0 sigma psi s0 ss h0 hs F hpower QG RG P a b ha hb cH c0 hcH hc0
local notation "oa" => originalAction k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0 psi F sF hF a b ha hb cH c0 hcH hc0
local notation "pq" => HomogeneousLangTranslationActionR8.quotientAction k inclH QG aa bb cs hcs
local notation "pi" => HomogeneousLangTranslationActionR8.intersectionAction k inclH inclJ P aa bb cs ct hcs hct
local notation "oq" => HomogeneousLangTranslationActionR8.quotientAction k (i 0) (Q 0) a b (cH 0) hcn
local notation "oi" => HomogeneousLangTranslationActionR8.intersectionAction k (i 0) j0 (Tq 0) a b (cH 0) c0 hcn hc0
local notation "eI" => intersectionIso k (Fin (r+1)) Gs H Js i js hi (targetClosed k r G H J0 i j0 hi hj0) (fun _=>hft) (fun _=>hqc) (fun _=>haff) Tq P S hProduct
local notation "qZero" => comparison k (Fin (r+1)) Gs H i Q QG ≫ Pi.π (fun d=>QuotientData.quotient (Q d)) 0
local notation "iZero" => Iso.hom eI ≫ Pi.π (fun d=>QuotientData.quotient (Tq d)) 0
local notation "red" => HomogeneousSkewLangProductR8.reductionIso k r G H J0 i j0 hi hj0 hft hqc haff hHft hHqc hJ0ft hJ0qc hQuotient Q R0 sigma psi s0 ss h0 hs F sF hF hpower QG RG P S hProduct

private theorem quotient_zero_translation (x : N × M) :
    (pq x).hom ≫ qZero=qZero ≫ (oq x).hom := by
  have hq : QG.quotientMap ≫ qZero=(Pi.π Gs 0).hom.hom ≫ (Q 0).quotientMap := by
    rw [comparison_projection,projection_square]
  exact projection_translation k QG (Q 0) (Pi.π Gs 0) qZero hq
    (aa x.1) (bb x.2) (a x.1) (b x.2)
    (pointTuple_zero k r G psi (a x.1)) (pointTuple_zero k r G psi (b x.2))
    (cs x.2).hom (cH 0 x.2).hom (hcs x.2) (hcn x.2)

private theorem orbit_zero_translation (x : N × M) :
    (pi x).hom ≫ iZero=iZero ≫ (oi x).hom := by
  exact projection_translation k P (Tq 0) (Pi.π Gs 0) iZero
    (intersectionIso_coordinate k (Fin (r+1)) Gs H Js i js hi
      (targetClosed k r G H J0 i j0 hi hj0) (fun _=>hft) (fun _=>hqc) (fun _=>haff) Tq P S hProduct 0)
    (aa x.1) (bb x.2) (a x.1) (b x.2)
    (pointTuple_zero k r G psi (a x.1)) (pointTuple_zero k r G psi (b x.2))
    (GroupSchemeIntersectionNormalizerR8.automorphism k inclH inclJ (bb x.2) (cs x.2) (ct x.2) (hcs x.2) (hct x.2)).hom
    (GroupSchemeIntersectionNormalizerR8.automorphism k (i 0) j0 (b x.2) (cH 0 x.2) (c0 x.2) (hcn x.2) (hc0 x.2)).hom
    (GroupSchemeIntersectionNormalizerR8.automorphism_normalizes k inclH inclJ (bb x.2) (cs x.2) (ct x.2) (hcs x.2) (hct x.2))
    (GroupSchemeIntersectionNormalizerR8.automorphism_normalizes k (i 0) j0 (b x.2) (cH 0 x.2) (c0 x.2) (hcn x.2) (hc0 x.2))

private theorem product_toOrbit (x : N × M) :
    (pa x).hom ≫ toOrbit k QG RG Skew SkewH Square Orbit=
      toOrbit k QG RG Skew SkewH Square Orbit ≫ (pi x).hom :=
  HomogeneousLangDiagramActionR8.action_toOrbit k QG RG Skew SkewH Square Orbit
    pq pi (HomogeneousLangTranslationActionR8.productAction k inclH inclJ QG RG aa bb cs ct hcs hct)
    (HomogeneousLangTranslationActionR8.graph_square k inclH inclJ QG RG Skew SkewH Square aa bb cs ct hcs hct haT hbT)
    (HomogeneousLangTranslationActionR8.orbit_square k inclH inclJ QG RG P Orbit OrbitSquare aa bb cs ct hcs hct) x

private theorem original_toOrbit (x : N × M) :
    (oa x).hom ≫ toOrbit k (Q 0) R0 F sF hF Orbit0=
      toOrbit k (Q 0) R0 F sF hF Orbit0 ≫ (oi x).hom :=
  HomogeneousLangDiagramActionR8.action_toOrbit k (Q 0) R0 F sF hF Orbit0
    oq oi (HomogeneousLangTranslationActionR8.productAction k (i 0) j0 (Q 0) R0 a b (cH 0) c0 hcn hc0)
    (HomogeneousLangTranslationActionR8.graph_square k (i 0) j0 (Q 0) R0 F sF hF a b (cH 0) c0 hcn hc0 ha hb)
    (HomogeneousLangTranslationActionR8.orbit_square k (i 0) j0 (Q 0) R0 (Tq 0) Orbit0 OriginalSquare a b (cH 0) c0 hcn hc0) x

theorem reduction_equivariant (x : N × M) :
    (pa x).hom ≫ (red).hom=(red).hom ≫ (oa x).hom := by
  apply HomogeneousLangDiagramActionR8.hom_ext k (Q 0) R0 F sF hF Orbit0
  · exact projection_intertwines (red).hom (toOrbit k (Q 0) R0 F sF hF Orbit0)
      (toOrbit k QG RG Skew SkewH Square Orbit) iZero (pa x).hom (oa x).hom (pi x).hom (oi x).hom
      (HomogeneousSkewLangProductR8.reductionIso_first k r G H J0 i j0 hi hj0 hft hqc haff hHft hHqc hJ0ft hJ0qc hQuotient Q R0 sigma psi s0 ss h0 hs F sF hF hpower QG RG P S hProduct)
      (product_toOrbit k r G H J0 i j0 sigma psi s0 ss h0 hs F hpower QG RG P a b ha hb cH c0 hcH hc0 x)
      (original_toOrbit k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0 psi F sF hF a b ha hb cH c0 hcH hc0 x)
      (orbit_zero_translation k r G H J0 i j0 hi hj0 hft hqc haff hQuotient psi P S hProduct a b cH c0 hcH hc0 x)
  · exact projection_intertwines (red).hom (toQuotient k (Q 0) R0 F sF hF Orbit0)
      (toQuotient k QG RG Skew SkewH Square Orbit) qZero (pa x).hom (oa x).hom (pq x).hom (oq x).hom
      (HomogeneousSkewLangProductR8.reductionIso_zero k r G H J0 i j0 hi hj0 hft hqc haff hHft hHqc hJ0ft hJ0qc hQuotient Q R0 sigma psi s0 ss h0 hs F sF hF hpower QG RG P S hProduct)
      (HomogeneousLangTranslationActionR8.action_toQuotient k inclH inclJ QG RG P Orbit OrbitSquare Skew SkewH Square aa bb cs ct hcs hct haT hbT x)
      (HomogeneousLangTranslationActionR8.action_toQuotient k (i 0) j0 (Q 0) R0 (Tq 0) Orbit0 OriginalSquare F sF hF a b (cH 0) c0 hcn hc0 ha hb x)
      (quotient_zero_translation k r G H i Q psi QG a b cH hcH x)
end Reduction
end Feit.HomogeneousSkewLangTranslationR8
