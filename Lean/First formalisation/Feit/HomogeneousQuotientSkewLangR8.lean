import Feit.HomogeneousQuotientSkewReductionR8
import Feit.HomogeneousQuotientSkewForwardR8

/-! The actual skew quotient-coordinate fiber is the original Lang fiber,
using the literal polynomial word identity. Both original projections are
retained; no inverse of a Frobenius map is introduced. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientSkewLangR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientIntersectionProductOrbitR8
open HomogeneousQuotientSkewWordR8 HomogeneousQuotientSkewOrbitR8
open HomogeneousQuotientSkewOrbitCoordinatesR8 HomogeneousLangProductCoordinatesR8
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
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
variable (Q : ∀d,QuotientData k G (H d) (i d))
variable (R0 : QuotientData k G J0 j0)
variable (sigma : Aut G) (psi : End G)
variable (s0 : H (Fin.last r) ⟶ J0) (ss : ∀d : Fin r,H d.castSucc ⟶ H d.succ)
variable (h0 : i (Fin.last r) ≫ (psi ≫ sigma.inv)=s0 ≫ j0)
variable (hs : ∀d : Fin r,i d.castSucc ≫ psi=ss d ≫ i d.succ)
local notation "Tq" => factorQuotient k r G H J0 i j0 hi hj0 hft hqc haff hQuotient
local notation "Rq" => targetQuotient k r G H J0 i j0 Q R0
local notation "Xi" => (fun d=>QuotientData.quotient (Q d))
local notation "Step" => quotientStep k r G H i psi ss hs Q
local notation "Wrap" => quotientWrap k r G H J0 i j0 sigma psi s0 h0 Q R0
local notation "Orbit0" => initialOrbit k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0
local notation "Orbit" => coordinateOrbit k (Fin (r+1)) (fun _=>G) H (targetGroup k r H J0) i (targetInclusion k r G H J0 i j0) Q Rq Tq
local notation "Graph" => coordinateGraph k (Fin (r+1)) (fun _=>G) H (targetGroup k r H J0) i (targetInclusion k r G H J0 i j0) Q Rq (predecessor r) (ambientStep k r G sigma psi) (subgroupStep k r H J0 s0 ss) (step_square k r G H J0 i j0 sigma psi s0 ss h0 hs)

variable (F : End G) (sF : H 0 ⟶ J0) (hF : i 0 ≫ F=sF ≫ j0)
variable (hpower : (psi^(r+1) : End G)=F ≫ sigma.hom)
local notation "Head" => SkewQuotientGraphReductionR8.firstCondition r Xi Step Wrap
local notation "RefGraph" => HomogeneousLangFiberR8.graphMap k (Q 0) R0 F sF hF

def referenceIso : pullback Orbit0 Head ≅
    HomogeneousLangFiberR8.locus k (Q 0) R0 F sF hF Orbit0 :=
  asIso (pullback.map Orbit0 Head Orbit0 RefGraph (𝟙 _) (𝟙 _) (𝟙 _)
    (by simp only [Category.comp_id,Category.id_comp])
    (by
      simp only [Category.comp_id,Category.id_comp]
      exact HomogeneousQuotientSkewForwardR8.firstCondition_eq_graphMap k r G H J0 i j0
        sigma psi s0 ss h0 hs Q R0 F sF hF hpower)) ≪≫
    (HomogeneousLangPullbackIsoR8.comparison k (Q 0) R0 F sF hF Orbit0).symm

theorem referenceIso_first :
    (referenceIso k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0
      sigma psi s0 ss h0 hs F sF hF hpower).hom ≫
      HomogeneousLangFiberR8.toOrbit k (Q 0) R0 F sF hF Orbit0=
    pullback.fst Orbit0 Head := by
  simp only [referenceIso,Iso.trans_hom,Category.assoc,Iso.symm_hom,
    HomogeneousLangPullbackIsoR8.comparison,HomogeneousLangPullbackIsoR8.fromPullback_first,
    asIso_hom,pullback.map,pullback.lift_fst,Category.comp_id]

theorem referenceIso_second :
    (referenceIso k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0
      sigma psi s0 ss h0 hs F sF hF hpower).hom ≫
      HomogeneousLangFiberR8.toQuotient k (Q 0) R0 F sF hF Orbit0=
    pullback.snd Orbit0 Head := by
  simp only [referenceIso,Iso.trans_hom,Category.assoc,Iso.symm_hom,
    HomogeneousLangPullbackIsoR8.comparison,HomogeneousLangPullbackIsoR8.fromPullback_second,
    asIso_hom,pullback.map,pullback.lift_snd,Category.comp_id]

def reductionIso : pullback Orbit Graph ≅
    HomogeneousLangFiberR8.locus k (Q 0) R0 F sF hF Orbit0 :=
  HomogeneousQuotientSkewReductionR8.reductionIso k r G H J0 i j0 hi hj0 hft hqc haff
    hQuotient Q R0 sigma psi s0 ss h0 hs ≪≫
      referenceIso k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0
        sigma psi s0 ss h0 hs F sF hF hpower

theorem reductionIso_first :
    (reductionIso k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0
      sigma psi s0 ss h0 hs F sF hF hpower).hom ≫
      HomogeneousLangFiberR8.toOrbit k (Q 0) R0 F sF hF Orbit0=
    pullback.fst Orbit Graph ≫ Pi.π (fun d=>(Tq d).quotient) 0 := by
  rw [reductionIso,Iso.trans_hom,Category.assoc,referenceIso_first]
  exact HomogeneousQuotientSkewReductionR8.reductionIso_first k r G H J0 i j0 hi hj0
    hft hqc haff hQuotient Q R0 sigma psi s0 ss h0 hs

theorem reductionIso_zero :
    (reductionIso k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0
      sigma psi s0 ss h0 hs F sF hF hpower).hom ≫
      HomogeneousLangFiberR8.toQuotient k (Q 0) R0 F sF hF Orbit0=
    pullback.snd Orbit Graph ≫ Pi.π Xi 0 := by
  rw [reductionIso,Iso.trans_hom,Category.assoc,referenceIso_second]
  exact HomogeneousQuotientSkewReductionR8.reductionIso_zero k r G H J0 i j0 hi hj0
    hft hqc haff hQuotient Q R0 sigma psi s0 ss h0 hs

end Feit.HomogeneousQuotientSkewLangR8
