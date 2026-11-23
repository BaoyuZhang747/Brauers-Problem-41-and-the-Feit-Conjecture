import Feit.CarterOriginalSupportR16
import Feit.CarterCoefficientSupportSpaceR16

/-! The actual support subspace attached to the original stable Carter pair
has dimension one, with all coefficient and overlap data derived internally. -/
noncomputable section
namespace Feit.CarterOriginalSupportDimensionR16

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterPositiveLeviUR15 CarterCoefficientIntertwinerR15
open CarterCoefficientSupportR15 CarterPairCoefficientR15
open ParabolicLeviProjectionR13 CoinductionSupport

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)

variable {d : ℕ} (J : Finset I) (hJ : J ⊆ b.support)
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) [Representation.IsIrreducible ρ]
  (w : D.W) (hpair : pairStabilizes C J ρ w)

include hBN hproduct hroot pin hpair in
theorem supportSpace_finrank :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    Module.finrank ℂ
      (CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b J)
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint
          (hgeo.full J hJ).product ρ) (C.representative w)) = 1 := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  obtain ⟨S, hS, _, _, _⟩ :=
    CarterOriginalSupportR16.exists_normalized_nonzero_coefficient
      C hBN hproduct hroot hgeo pin J hJ ρ w hpair (orderOf w) (pow_orderOf_eq_one w)
  exact CarterCoefficientSupportSpaceR16.supportSpace_finrank
    (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
    ρ (C.representative w) (representative_mem_normalizer C hBN hroot J ρ w hpair) S hS
    (CarterOriginalSupportR16.stable_overlap C hBN hproduct hroot hgeo pin J hJ w hpair.1)

end Feit.CarterOriginalSupportDimensionR16
