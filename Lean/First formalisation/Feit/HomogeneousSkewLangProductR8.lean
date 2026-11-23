import Feit.HomogeneousQuotientSkewLangR8

/-! The actual Lang scheme of the product with varying radicals is
isomorphic to the original Lang scheme under the precise forward word
relation. All full intersections and quotient maps are retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousSkewLangProductR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientFiniteProductR8
open HomogeneousQuotientProductNaturalityR8 HomogeneousQuotientIntersectionProductR8
open HomogeneousQuotientIntersectionMapR8 HomogeneousQuotientSkewWordR8
open HomogeneousQuotientSkewOrbitR8 HomogeneousQuotientSkewOrbitCoordinatesR8
variable (k : Type) [Field k] (r : ℕ)
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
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

include hHft hJ0ft in
theorem targetFiniteType (d : Fin (r+1)) : LocallyOfFiniteType (Js d).X.hom :=
  Fin.cases hJ0ft (fun a=>hHft a.succ) d

include hHqc hJ0qc in
theorem targetQuasiCompact (d : Fin (r+1)) : QuasiCompact (Js d).X.hom :=
  Fin.cases hJ0qc (fun a=>hHqc a.succ) d

local notation "Orbit" => orbit k inclH inclJ QG RG P
local notation "ProductIso" => HomogeneousLangProductCoordinatesR8.geometryIso k (Fin (r+1)) Gs H Js i js hi (targetClosed k r G H J0 i j0 hi hj0) (fun _=>hft) (fun _=>hqc) (fun _=>haff) hHft hHqc (targetFiniteType k r H J0 hHft hJ0ft) (targetQuasiCompact k r H J0 hHqc hJ0qc) Q Rq Tq QG RG P S hProduct (predecessor r) (ambientStep k r G sigma psi) (subgroupStep k r H J0 s0 ss) (step_square k r G H J0 i j0 sigma psi s0 ss h0 hs)

def reductionIso : HomogeneousLangFiberR8.locus k QG RG Skew SkewH Square Orbit ≅
    HomogeneousLangFiberR8.locus k (Q 0) R0 F sF hF Orbit0 :=
  ProductIso ≪≫ HomogeneousQuotientSkewLangR8.reductionIso k r G H J0 i j0 hi hj0 hft hqc haff
    hQuotient Q R0 sigma psi s0 ss h0 hs F sF hF hpower

theorem reductionIso_first :
    (reductionIso k r G H J0 i j0 hi hj0 hft hqc haff hHft hHqc hJ0ft hJ0qc hQuotient Q R0
      sigma psi s0 ss h0 hs F sF hF hpower QG RG P S hProduct).hom ≫
      HomogeneousLangFiberR8.toOrbit k (Q 0) R0 F sF hF Orbit0=
    HomogeneousLangFiberR8.toOrbit k QG RG Skew SkewH Square Orbit ≫
      (intersectionIso k (Fin (r+1)) Gs H Js i js hi (targetClosed k r G H J0 i j0 hi hj0)
        (fun _=>hft) (fun _=>hqc) (fun _=>haff) Tq P S hProduct).hom ≫
      Pi.π (fun d=>(Tq d).quotient) 0 := by
  rw [reductionIso,Iso.trans_hom,Category.assoc,HomogeneousQuotientSkewLangR8.reductionIso_first,
    ←Category.assoc,HomogeneousLangProductCoordinatesR8.geometryIso_first,Category.assoc]

theorem reductionIso_zero :
    (reductionIso k r G H J0 i j0 hi hj0 hft hqc haff hHft hHqc hJ0ft hJ0qc hQuotient Q R0
      sigma psi s0 ss h0 hs F sF hF hpower QG RG P S hProduct).hom ≫
      HomogeneousLangFiberR8.toQuotient k (Q 0) R0 F sF hF Orbit0=
    HomogeneousLangFiberR8.toQuotient k QG RG Skew SkewH Square Orbit ≫
      comparison k (Fin (r+1)) Gs H i Q QG ≫ Pi.π (fun d=>(Q d).quotient) 0 := by
  rw [reductionIso,Iso.trans_hom,Category.assoc,HomogeneousQuotientSkewLangR8.reductionIso_zero,
    ←Category.assoc,HomogeneousLangProductCoordinatesR8.geometryIso_second,Category.assoc]

end Feit.HomogeneousSkewLangProductR8
