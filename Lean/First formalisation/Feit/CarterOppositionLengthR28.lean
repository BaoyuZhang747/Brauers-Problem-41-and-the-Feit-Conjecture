import Feit.CarterOppositionWeylCommutationR28
import Feit.CarterOppositionRadicalExchangeR25
import Feit.RootInversionLengthR15

/-! The original opposition length identity for every distinguished normalizer.
Its proof uses actual inversion roots and opposition signs. No length formula
or operator-composition identity is supplied as an assumption. -/
noncomputable section
namespace Feit.CarterOppositionLengthR28
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOppositionQuotientR24 CarterOppositionRadicalExchangeR25
open CarterOppositionWeylCommutationR28

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (longest : StandardLongestChoices C) (J : Finset I) (hJ : J ⊆ b.support)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)

include hJ hminus in
private theorem inverse_opposition_negative (a : I)
    (hp : b.IsPos a) (ha : a ∉ C.rootsIn J) :
    ¬ b.IsPos (C.act (opposition C longest J)⁻¹ a) := by
  have hc : C.act (opposition C longest J)
      (C.act (opposition C longest J)⁻¹ a) = a := by
    simp [RootCoordinates.act]
  have hout : C.act (opposition C longest J)⁻¹ a ∉ C.rootsIn J := by
    intro h
    apply ha
    have hm := (opposition_rootsIn_iff C longest J hJ hminus _).mpr h
    simpa only [hc] using hm
  have hs := opposition_sign C longest J hJ hminus
    (C.act (opposition C longest J)⁻¹ a) hout
  rw [hc] at hs
  exact hs.mp hp

include hJ hminus in
theorem length_mul_opposition_add (w : D.W) (hw : C.imageSimple w J = J) :
    C.coxeter.length (w * opposition C longest J) + C.coxeter.length w =
      C.coxeter.length (opposition C longest J) := by
  apply RootInversionLengthR15.length_mul_add_eq_of_inversions_negative
    P b C.coxeter C.rootWeyl C.simple_compat
  intro a hp hn
  change ¬ b.IsPos (C.act (opposition C longest J)⁻¹ a)
  apply inverse_opposition_negative C longest J hJ hminus a hp
  intro ha
  apply hn
  exact CarterPositiveSubsystemTransportR15.isPos_act_of_mem_rootsIn
    C J J hJ hJ w hw a hp ha

include hJ hminus in
theorem length_opposition_mul_add (w : D.W) (hw : C.imageSimple w J = J) :
    C.coxeter.length (opposition C longest J * w) + C.coxeter.length w =
      C.coxeter.length (opposition C longest J) := by
  have hc : opposition C longest J * w = w * opposition C longest J :=
    opposition_commutes C longest J hJ hminus w hw
  rw [hc]
  exact length_mul_opposition_add C longest J hJ hminus w hw

end Feit.CarterOppositionLengthR28
