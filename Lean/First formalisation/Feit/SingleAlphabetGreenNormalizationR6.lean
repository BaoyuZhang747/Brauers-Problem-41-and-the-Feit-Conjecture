import Feit.FiniteGreenSingleSchurR6

/-! The characteristic normalization on an actual supported degree-one
alphabet is exactly the local partition statistic. This removes the unused
orbit labels from the already constructed rational Green coordinate while
retaining the literal signed Q and the original unitary global sign. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SingleAlphabetGreenNormalizationR6
open FiniteGreenAlphabetR3 PartitionShapeEquivalenceR3 PartitionJordanStringsR3
open FinitePrimaryBasisIndicesR3 MultialphabetSupportProjectionR6
open SupportedSingleAlphabetR6 FiniteGreenValueCoordinatesR3

variable {O : Type*} [Fintype O] [DecidableEq O]
  (d : O → ℕ) (n : ℕ) (i : Index d n) (o₀ : O) (ho₀ : d o₀ = 1)
  (hi : supportedPattern d n {o₀} i.1)

include ho₀ hi in
theorem weightedStatistic_single :
    CharacteristicBasisNormalizationR3.weightedStatistic d (labels d n i) =
      partitionStatistic (selectedPartition d n n i o₀ ho₀ hi).val := by
  rw [CharacteristicBasisNormalizationR3.weightedStatistic, Finset.sum_eq_single o₀]
  · rw [ho₀, one_mul]
    rfl
  · intro o _ hne
    have hz : (diagram (i.2 o)).card = 0 :=
      (diagram_card (i.2 o)).trans (hi o (by simpa only [Finset.mem_singleton] using hne))
    have he : diagram (i.2 o) = ⊥ := by
      apply YoungDiagram.ext
      exact Finset.card_eq_zero.mp hz
    change d o * partitionStatistic (diagram (i.2 o)) = 0
    rw [he]
    have hlen : (⊥ : YoungDiagram).colLen 0 = 0 :=
      Nat.eq_zero_of_le_zero (colLen_le_card (⊥ : YoungDiagram) 0)
    unfold partitionStatistic
    have hzsum : (∑ j : Fin ((⊥ : YoungDiagram).colLen 0),
        j.val * (⊥ : YoungDiagram).rowLen j.val) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact False.elim (by have hj := j.isLt; omega)
    rw [hzsum, mul_zero]
  · simp

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

/-- Literal normalized Schur--HL coefficient in the degree-sized alphabet. -/
def schurHLValue (Q : ℚ) (n : ℕ) (lam mu : PartitionOf n) : ℚ :=
  Q ^ partitionStatistic mu.val *
    SpecializedHallLittlewoodBasisR3.coefficients h hb
      (SpecializedHallLittlewoodBasisR3.parameterEvaluation Q⁻¹)
      (FiniteSchurHomogeneityR3.schurVector ℚ n n ((partitionEquiv n).symm lam))
      ((partitionEquiv n).symm mu)

variable (hd : ∀ o, 0 < d o)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)

include hdual hs in
theorem linearCoordinate_local (Q : ℚ) (hQ : Q ≠ 0) (lam : PartitionOf n) :
    linearCoordinate h hb d n hd Q hQ lam i =
      schurHLValue h hb Q n lam (selectedPartition d n n i o₀ ho₀ hi) := by
  rw [FiniteGreenSingleSchurR6.linearCoordinate_supported d n hd o₀ ho₀
    hdual h hb hs i hi Q hQ lam, weightedStatistic_single d n i o₀ ho₀ hi]
  rfl

include hdual hs in
theorem unitaryCoordinate_local (Q : ℚ) (hQ : Q ≠ 0) (lam : PartitionOf n) :
    unitaryCoordinate h hb d n hd Q hQ lam i =
      (-1 : ℚ)^(n/2 + partitionStatistic lam.val.transpose) *
        schurHLValue h hb Q n lam (selectedPartition d n n i o₀ ho₀ hi) := by
  rw [unitaryCoordinate_eq_signed,
    linearCoordinate_local d n i o₀ ho₀ hi h hb hd hdual hs Q hQ lam]

end Feit.SingleAlphabetGreenNormalizationR6
