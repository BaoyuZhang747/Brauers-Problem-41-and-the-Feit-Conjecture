import Feit.HomogeneousQuotientSkewOrbitCoordinatesR8
import Feit.HomogeneousLangProductCoordinatesR8

/-! Actual skew quotient-orbit pullback reduction. The map and its inverse
are constructed using only the forward quotient maps and the inverse of
the genuine algebraic automorphism sigma. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientSkewReductionR8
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

theorem graph_square :
    Graph ≫ prod.map (𝟙 _) (targetSplit k r G H J0 i j0 Q R0).hom =
      SkewQuotientCoordinateDiagramR8.quotientGraph r Xi Step Wrap := by
  apply prod.hom_ext
  · simp only [coordinateGraph,SkewQuotientCoordinateDiagramR8.quotientGraph,
      Category.assoc,prod.map_fst,prod.lift_fst_assoc,prod.lift_fst,Category.comp_id]
  · simp only [coordinateGraph,SkewQuotientCoordinateDiagramR8.quotientGraph,
      Category.assoc,prod.map_snd,prod.lift_snd_assoc,prod.lift_snd]
    exact coordinate_skew k r G H J0 i j0 sigma psi s0 ss h0 hs Q R0

def coordinateIso : pullback Orbit Graph ≅
    pullback (SkewQuotientCoordinateDiagramR8.productOrbit r Xi Orbit0)
      (SkewQuotientCoordinateDiagramR8.quotientGraph r Xi Step Wrap) :=
  asIso (pullback.map _ _ _ _
    (splitIso k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q).hom (𝟙 _)
    (prod.map (𝟙 _) (targetSplit k r G H J0 i j0 Q R0).hom)
    (coordinate_orbit k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0)
    (by simpa only [Category.id_comp] using
      graph_square k r G H J0 i j0 Q R0 sigma psi s0 ss h0 hs))

def reductionIso : pullback Orbit Graph ≅
    pullback Orbit0 (SkewQuotientGraphReductionR8.firstCondition r Xi Step Wrap) :=
  coordinateIso k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0 sigma psi s0 ss h0 hs ≪≫
    SkewQuotientCoordinateDiagramR8.reductionIso r Xi Step Wrap Orbit0

theorem reductionIso_first :
    (reductionIso k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0 sigma psi s0 ss h0 hs).hom ≫
      pullback.fst Orbit0 (SkewQuotientGraphReductionR8.firstCondition r Xi Step Wrap) =
    pullback.fst Orbit Graph ≫ Pi.π (fun d=>(Tq d).quotient) 0 := by
  simp only [reductionIso,Iso.trans_hom,Category.assoc,
    SkewQuotientCoordinateDiagramR8.reductionIso_first,coordinateIso,asIso_hom,
    pullback.map,pullback.lift_fst_assoc,splitIso_first]

theorem reductionIso_zero :
    (reductionIso k r G H J0 i j0 hi hj0 hft hqc haff hQuotient Q R0 sigma psi s0 ss h0 hs).hom ≫
      pullback.snd Orbit0 (SkewQuotientGraphReductionR8.firstCondition r Xi Step Wrap) =
    pullback.snd Orbit Graph ≫ Pi.π Xi 0 := by
  simp only [reductionIso,Iso.trans_hom,Category.assoc,
    SkewQuotientCoordinateDiagramR8.reductionIso_zero,coordinateIso,asIso_hom,
    pullback.map,pullback.lift_snd_assoc,Category.id_comp]

end Feit.HomogeneousQuotientSkewReductionR8
