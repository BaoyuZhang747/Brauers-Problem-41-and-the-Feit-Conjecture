import Feit.CarterOppositionRadicalExchangeR25
import Feit.CarterReducedRawValueR25

/-! The original opposition inversion subgroup is exactly the full original
positive radical. The count follows using the same original field pinning
and proved reduced-root product theorem; no norm or count is supplied. -/
noncomputable section
namespace Feit.CarterOppositionFullRadicalR28
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOppositionQuotientR24 CarterOppositionRadicalExchangeR25
open CarterReducedRawValueR25

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (longest : StandardLongestChoices C) (J : Finset I) (hJ : J ⊆ b.support)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)
  (hproduct : ReducedWordProduct C)

include hJ hminus hproduct in
private theorem radical_le_inverse_inversion :
    C.radical b J ≤ C.inversionU (opposition C longest J)⁻¹ := by
  rw [CarterInversionGeneratedR15.inversion_eq_generated C hproduct]
  change C.generatedRoots {a | b.IsPos a ∧ a ∉ C.rootsIn J} ≤ _
  apply iSup_le
  intro a
  apply iSup_le
  intro ha
  have he : C.act (opposition C longest J)
      (C.act (opposition C longest J)⁻¹ a) = a := by
    simp [RootCoordinates.act]
  have hout : C.act (opposition C longest J)⁻¹ a ∉ C.rootsIn J := by
    intro hz
    apply ha.2
    exact he ▸ (opposition_rootsIn_iff C longest J hJ hminus _).mpr hz
  have hneg : ¬b.IsPos (C.act (opposition C longest J)⁻¹ a) :=
    (opposition_sign C longest J hJ hminus _ hout).mp (he.symm ▸ ha.1)
  exact le_iSup_of_le a (le_iSup_of_le ⟨ha.1, hneg⟩ le_rfl)

include hJ hminus hproduct in
theorem reducedU_eq_radical :
    C.reducedU J (opposition C longest J) = C.radical b J := by
  exact inf_eq_left.mpr (radical_le_inverse_inversion C longest J hJ hminus hproduct)

include hJ hminus hproduct in
theorem radical_card {k : Type*} [Field k] [Fintype k]
    (pin : SplitFieldPinning C k) :
    Nat.card (C.radical b J) = Fintype.card k ^ C.coxeter.length (opposition C longest J) := by
  rw [← reducedU_eq_radical C longest J hJ hminus hproduct]
  exact reducedU_card C pin hproduct J J hJ hJ (opposition C longest J)
    (opposition_imageSimple C longest J hJ hminus)

end Feit.CarterOppositionFullRadicalR28
