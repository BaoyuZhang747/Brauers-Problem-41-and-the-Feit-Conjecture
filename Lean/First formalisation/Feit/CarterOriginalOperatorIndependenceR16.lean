import Feit.CarterOriginalSupportR16
import Feit.CarterStableWallOutsideParabolicR16
import Feit.CarterCoefficientTraceZeroR16
import Feit.TraceZeroOperatorIndependenceR16

/-! The SAME original coefficient operator, with any nonzero normalization,
is independent of the identity away from the trivial Weyl element. Actual
overlap, nonvanishing and trace zero are derived from the original geometry. -/
noncomputable section
namespace Feit.CarterOriginalOperatorIndependenceR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterCoefficientIntertwinerR15 CarterCoefficientSupportR15 CarterPairCoefficientR15
open ParabolicLeviProjectionR13 CoinductionSupport

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  {d : ℕ} (J : Finset I) (hJ : J ⊆ b.support)
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  [Representation.IsIrreducible rho]
  (w : D.W) (hpair : pairStabilizes C J rho w)
  (S : (Module.End ℂ (Fin d → ℂ))ˣ)
  (hS : ∀ (l : C.levi J) (v : Fin d → ℂ),
    S.val (rho (inverseLeviAction (C.levi J) (C.representative w)
      (representative_mem_normalizer C hBN hroot J rho w hpair) l) v) =
      rho l (S.val v))

include hproduct pin in
theorem linearIndependent_one (hw : w ≠ 1) (c : ℂ) (hc : c ≠ 0) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    LinearIndependent ℂ ![c • (coefficientThetaMap
      (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
      (hgeo.full J hJ).disjoint (hgeo.full J hJ).product rho
      (C.representative w) (representative_mem_normalizer C hBN hroot J rho w hpair)
      S.val hS).toLinearMap, 1] := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  letI : Nontrivial rho.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (C.levi J)) rho.asModule
  letI : Nontrivial (Fin d → ℂ) := rho.asModuleEquiv.symm.toEquiv.nontrivial
  let rhoP := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product rho
  let V := Representation.coindV (C.parabolic b J).subtype rhoP
  letI : Nontrivial V := (supportedUnit_injective (C.parabolic b J) rhoP).nontrivial
  let E := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
    rho (C.representative w) (representative_mem_normalizer C hBN hroot J rho w hpair)
    S.val hS
  have hne : E ≠ 0 := coefficientThetaMap_ne_zero
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (hgeo.full J hJ).disjoint (hgeo.full J hJ).product rho
    (C.representative w) (representative_mem_normalizer C hBN hroot J rho w hpair)
    S hS (CarterOriginalSupportR16.stable_overlap
      C hBN hproduct hroot hgeo pin J hJ w hpair.1)
  have hlinear : E.toLinearMap ≠ 0 := by
    intro he
    exact hne (Representation.IntertwiningMap.ext he)
  have hout : C.representative w ∉ C.parabolic b J := by
    intro hn
    exact hw (CarterStableWallOutsideParabolicR16.eq_one_of_stable_lift_mem
      C hBN hproduct hroot hgeo pin J hJ w hpair.1 hn)
  have htrace : LinearMap.trace ℂ V E.toLinearMap = 0 :=
    CarterCoefficientTraceZeroR16.trace_coefficientThetaMap
      (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
      (hgeo.full J hJ).disjoint (hgeo.full J hJ).product rho
      (C.representative w) (representative_mem_normalizer C hBN hroot J rho w hpair)
      S.val hS hout
  exact TraceZeroOperatorIndependenceR16.linearIndependent_one
    (c • E.toLinearMap) (smul_ne_zero hc hlinear) (by rw [map_smul, htrace, smul_zero])

end Feit.CarterOriginalOperatorIndependenceR16
