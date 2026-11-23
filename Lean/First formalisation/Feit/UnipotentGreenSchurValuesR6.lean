import Feit.SingleAlphabetGreenNormalizationR6
import Feit.GreenFormulaCharactersR3

/-! At a genuine unipotent GL/GU element the fixed rational Green value is
the explicit local Schur--HL coefficient. Its label is proved to be the
actual primary partition of the mapped matrix at one. Canonical-character
corollaries use only the existing universal realization input. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe v
namespace Feit.UnipotentGreenSchurValuesR6
open FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FinitePrimaryBasisIndicesR3 BoundedMatrixPrimaryDataR3
open FiniteGreenMatrixValuesR3 TorusFourierSupportProjectionR6
open SupportedSingleAlphabetR6 SingleAlphabetGreenNormalizationR6
open UnipotentGreenSingleAlphabetR6 PartitionJordanStringsR3

section Linear
variable (F : Type) [Field F] [Finite F] (L : Type v) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{v,v})
  {I : Type} [Fintype I] [DecidableEq I] (hn : 1 ≤ Fintype.card I)
  (g : (Matrix I I F)ˣ) (hu : IsNilpotent (g.val - 1))

def linearPartition : PartitionOf (Fintype.card I) :=
  selectedPartition (linearDegree F L) (Fintype.card I) (Fintype.card I)
    (linearIndex F L hJordan g)
    (fixedAlphabet (scalarFrobenius F L) (Fintype.card I) hn 1)
    (degree_fixedAlphabet (scalarFrobenius F L) (Fintype.card I) hn 1)
    (linearIndex_supported F L hJordan hn g hu)

theorem linearPartition_val :
    (linearPartition F L hJordan hn g hu).val =
      MatrixPrimaryPartitionR3.primaryPartition hJordan (g.val.map (algebraMap F L)) 1 := by
  change labels _ _ (linearIndex F L hJordan g)
    (fixedAlphabet (scalarFrobenius F L) (Fintype.card I) hn 1) = _
  rw [labels_linearIndex]
  change linearOrbitPartition F L hJordan g (Quotient.mk _ 1) = _
  rw [linearOrbitPartition_mk, Units.val_one]

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)

include hs hdual in
theorem linearValue_schur (lam : PartitionOf (Fintype.card I)) :
    linearValue h hb F L hJordan lam g =
      schurHLValue h hb (Nat.card F) (Fintype.card I) lam
        (linearPartition F L hJordan hn g hu) :=
  linearCoordinate_local (linearDegree F L) (Fintype.card I)
    (linearIndex F L hJordan g)
    (fixedAlphabet (scalarFrobenius F L) (Fintype.card I) hn 1)
    (degree_fixedAlphabet (scalarFrobenius F L) (Fintype.card I) hn 1)
    (linearIndex_supported F L hJordan hn g hu) h hb
    (fun o => (linearDegree_bounds F L o).1) hdual hs (Nat.card F)
    (fieldCard_ne_zero F) lam

end Linear

theorem transport_schurHLValue
    (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    {G : Type*} (Q : ℚ) (m n : ℕ) (e : m = n)
    (f : PartitionOf m → G → ℚ) (mu : PartitionOf m) (g : G)
    (hf : ∀ lam, f lam g = schurHLValue h hb Q m lam mu) (lam : PartitionOf n) :
    (Eq.mp (congrArg (fun k => PartitionOf k → G → ℚ) e) f) lam g =
      schurHLValue h hb Q n lam ⟨mu.val, mu.property.trans e⟩ := by
  subst n
  exact hf lam

section LinearN
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (n : ℕ) (hn : 0 < n) (g : (Matrix (Fin n) (Fin n) F)ˣ)
  (hu : IsNilpotent (g.val - 1))

def linearPartitionN : PartitionOf n :=
  ⟨(linearPartition F L hJordan
      (by simpa only [Fintype.card_fin] using Nat.succ_le_of_lt hn) g hu).val,
    by simpa only [Fintype.card_fin] using
      (linearPartition F L hJordan
        (by simpa only [Fintype.card_fin] using Nat.succ_le_of_lt hn) g hu).property⟩

theorem linearPartitionN_val :
    (linearPartitionN F L hJordan n hn g hu).val =
      MatrixPrimaryPartitionR3.primaryPartition hJordan (g.val.map (algebraMap F L)) 1 :=
  linearPartition_val F L hJordan _ g hu

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)

include hs hdual in
theorem linearValueN_schur (lam : PartitionOf n) :
    GreenCharacterFormulaInputR3.linearValueN h hb F L hJordan n lam g =
      schurHLValue h hb (Nat.card F) n lam (linearPartitionN F L hJordan n hn g hu) := by
  have hdim : 1 ≤ Fintype.card (Fin n) := by
    simpa only [Fintype.card_fin] using Nat.succ_le_of_lt hn
  have he := transport_schurHLValue h hb (Nat.card F)
    (Fintype.card (Fin n)) n (Fintype.card_fin n)
    (linearValue h hb F L hJordan) (linearPartition F L hJordan hdim g hu) g
    (linearValue_schur F L hJordan hdim g hu h hb hs hdual) lam
  simpa only [GreenCharacterFormulaInputR3.linearValueN, linearPartitionN] using he

include hs hdual in
theorem linearCharacter_schur
    (hGL : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
    (lam : PartitionOf n) :
    GreenFormulaCharactersR3.linearCharacter h hb hJordan hGL F L n hn lam g =
      (schurHLValue h hb (Nat.card F) n lam (linearPartitionN F L hJordan n hn g hu) : ℂ) := by
  rw [GreenFormulaCharactersR3.linearCharacter_apply,
    linearValueN_schur F L hJordan n hn g hu h hb hs hdual lam]

end LinearN

section Unitary
open CenteredStandardUnitaryGroupR3 StandardUnitaryPrimaryDataNR3
open FiniteUnitaryEigenKernelProfilesR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (L : Type v) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{v,v})
  (n : ℕ) (hn : 1 ≤ n) (g : standardGU F K hquad n)
  (hu : IsNilpotent (g.val.val - 1))

def unitaryPartition : PartitionOf n :=
  selectedPartition (unitaryDegree F L) n n (standardIndex F K L hquad e hJordan n g)
    (fixedAlphabet (inverseFrobenius F L) n hn 1)
    (degree_fixedAlphabet (inverseFrobenius F L) n hn 1)
    (standardIndex_supported F K hquad L e hJordan n hn g hu)

theorem unitaryPartition_val :
    (unitaryPartition F K hquad L e hJordan n hn g hu).val =
      MatrixPrimaryPartitionR3.primaryPartition hJordan (g.val.val.map e) 1 := by
  change labels _ _ (standardIndex F K L hquad e hJordan n g)
    (fixedAlphabet (inverseFrobenius F L) n hn 1) = _
  rw [labels_standardIndex]
  exact standardDataN_value F K L hquad e hJordan n g _ 1 rfl

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)

include hs hdual in
theorem unitaryValue_schur (lam : PartitionOf n) :
    unitaryValue h hb F K L hquad e hJordan n lam g =
      (-1 : ℚ)^(n/2 + FiniteGreenAlphabetR3.partitionStatistic lam.val.transpose) *
        schurHLValue h hb (-(Nat.card F : ℚ)) n lam
          (unitaryPartition F K hquad L e hJordan n hn g hu) :=
  unitaryCoordinate_local (unitaryDegree F L) n (standardIndex F K L hquad e hJordan n g)
    (fixedAlphabet (inverseFrobenius F L) n hn 1)
    (degree_fixedAlphabet (inverseFrobenius F L) n hn 1)
    (standardIndex_supported F K hquad L e hJordan n hn g hu) h hb
    (fun o => (unitaryDegree_bounds F L o).1) hdual hs (-(Nat.card F : ℚ))
    (neg_ne_zero.mpr (fieldCard_ne_zero F)) lam

end Unitary

end Feit.UnipotentGreenSchurValuesR6
