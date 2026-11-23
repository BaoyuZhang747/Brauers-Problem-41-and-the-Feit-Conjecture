import Feit.GreenFormulaCharactersR3
import Feit.FullGreenFormulaCharactersR4
import Feit.RankZeroCharacterFactorsR6

/-! Canonical Green characters at every rank. Positive ranks retain the exact
existing formula-defined characters. Rank zero uses the proved actual trivial
character of the empty matrix group. In particular this does not extend any
published positive-rank formula input, or assert a rank-zero formula identity. -/

noncomputable section
namespace Feit.GreenAllRankCharactersR6
open PartitionJordanStringsR3 FiniteTorusDualLabelsR3
open NilpotentJordanBasisInputR3 CenteredStandardUnitaryGroupR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section LinearUnipotent
variable (hGL : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

def linearUnipotent (n : ℕ) (lam : PartitionOf n) :
    Irr ((Matrix (Fin n) (Fin n) F)ˣ) :=
  if hn : 0 < n then GreenFormulaCharactersR3.linearCharacter h hb hJordan hGL F L n hn lam
  else by
    have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    exact RankZeroCharacterFactorsR6.linearCharacter F

theorem linearUnipotent_pos (n : ℕ) (hn : 0 < n) (lam : PartitionOf n) :
    linearUnipotent h hb hJordan hGL F L n lam =
      GreenFormulaCharactersR3.linearCharacter h hb hJordan hGL F L n hn lam :=
  dif_pos hn

theorem linearUnipotent_zero (lam : PartitionOf 0) :
    linearUnipotent h hb hJordan hGL F L 0 lam =
      RankZeroCharacterFactorsR6.linearCharacter F :=
  RankZeroCharacterFactorsR6.linearCharacter_unique F _

@[simp] theorem linearUnipotent_zero_apply (lam : PartitionOf 0)
    (g : (Matrix (Fin 0) (Fin 0) F)ˣ) :
    linearUnipotent h hb hJordan hGL F L 0 lam g = 1 := by
  rw [linearUnipotent_zero, RankZeroCharacterFactorsR6.linearCharacter_apply]

end LinearUnipotent

section LinearFull
variable (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

def linearFull (n : ℕ) (lam : LinearLabels F L n) :
    Irr ((Matrix (Fin n) (Fin n) F)ˣ) :=
  if hn : 0 < n then FullGreenFormulaCharactersR4.linearCharacter h hb hJordan hGL F L n hn lam
  else by
    have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    exact RankZeroCharacterFactorsR6.linearCharacter F

theorem linearFull_pos (n : ℕ) (hn : 0 < n) (lam : LinearLabels F L n) :
    linearFull h hb hJordan hGL F L n lam =
      FullGreenFormulaCharactersR4.linearCharacter h hb hJordan hGL F L n hn lam :=
  dif_pos hn

theorem linearFull_zero (lam : LinearLabels F L 0) :
    linearFull h hb hJordan hGL F L 0 lam =
      RankZeroCharacterFactorsR6.linearCharacter F :=
  RankZeroCharacterFactorsR6.linearCharacter_unique F _

@[simp] theorem linearFull_zero_apply (lam : LinearLabels F L 0)
    (g : (Matrix (Fin 0) (Fin 0) F)ˣ) :
    linearFull h hb hJordan hGL F L 0 lam g = 1 := by
  rw [linearFull_zero, RankZeroCharacterFactorsR6.linearCharacter_apply]

end LinearFull

section UnitaryUnipotent
variable (hGU : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)

def unitaryUnipotent (n : ℕ) (lam : PartitionOf n) : Irr (standardGU F K hquad n) :=
  if hn : 0 < n then
    GreenFormulaCharactersR3.unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam
  else by
    have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    exact RankZeroCharacterFactorsR6.unitaryCharacter F K hquad

theorem unitaryUnipotent_pos (n : ℕ) (hn : 0 < n) (lam : PartitionOf n) :
    unitaryUnipotent h hb hJordan hGU F K L hquad e n lam =
      GreenFormulaCharactersR3.unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam :=
  dif_pos hn

theorem unitaryUnipotent_zero (lam : PartitionOf 0) :
    unitaryUnipotent h hb hJordan hGU F K L hquad e 0 lam =
      RankZeroCharacterFactorsR6.unitaryCharacter F K hquad :=
  RankZeroCharacterFactorsR6.unitaryCharacter_unique F K hquad _

@[simp] theorem unitaryUnipotent_zero_apply (lam : PartitionOf 0)
    (g : standardGU F K hquad 0) :
    unitaryUnipotent h hb hJordan hGU F K L hquad e 0 lam g = 1 := by
  rw [unitaryUnipotent_zero, RankZeroCharacterFactorsR6.unitaryCharacter_apply]

end UnitaryUnipotent

section UnitaryFull
variable (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)

def unitaryFull (n : ℕ) (lam : UnitaryLabels F L n) : Irr (standardGU F K hquad n) :=
  if hn : 0 < n then
    FullGreenFormulaCharactersR4.unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam
  else by
    have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    exact RankZeroCharacterFactorsR6.unitaryCharacter F K hquad

theorem unitaryFull_pos (n : ℕ) (hn : 0 < n) (lam : UnitaryLabels F L n) :
    unitaryFull h hb hJordan hGU F K L hquad e n lam =
      FullGreenFormulaCharactersR4.unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam :=
  dif_pos hn

theorem unitaryFull_zero (lam : UnitaryLabels F L 0) :
    unitaryFull h hb hJordan hGU F K L hquad e 0 lam =
      RankZeroCharacterFactorsR6.unitaryCharacter F K hquad :=
  RankZeroCharacterFactorsR6.unitaryCharacter_unique F K hquad _

@[simp] theorem unitaryFull_zero_apply (lam : UnitaryLabels F L 0)
    (g : standardGU F K hquad 0) :
    unitaryFull h hb hJordan hGU F K L hquad e 0 lam g = 1 := by
  rw [unitaryFull_zero, RankZeroCharacterFactorsR6.unitaryCharacter_apply]

end UnitaryFull
end Feit.GreenAllRankCharactersR6
