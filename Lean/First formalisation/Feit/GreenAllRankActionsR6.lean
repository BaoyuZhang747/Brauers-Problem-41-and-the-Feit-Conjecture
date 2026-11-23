import Feit.GreenAllRankCharactersR6
import Feit.FullGreenCharacterGaloisR5
import Feit.FullGreenCharacterDeterminantR5
import Feit.FullGreenCharacterInjectivityR5
import Feit.FullGreenCharacterCyclotomicR6

/-! Actual full canonical Green characters at every rank: coefficient and
determinant actions, injectivity, and their exact return criteria. Positive
ranks reuse the proved formula results. At rank zero the bounded orbit type
is empty and the actual matrix group is trivial; no new formula input is used. -/

noncomputable section
namespace Feit.GreenAllRankActionsR6
open GreenAllRankCharactersR6 FiniteTorusDualLabelsR3
open FiniteTorusDualOrbitsR3
open FiniteTorusCharacterFourierR3 DeterminantTorusCharactersR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open NilpotentJordanBasisInputR3 CenteredStandardUnitaryGroupR3

theorem zero_orbits_isEmpty {T : Type*} [Group T] (phi : MulAut T) (m : ℕ) :
    IsEmpty (BoundedDualOrbits phi m ℂ 0) := by
  refine ⟨fun o => ?_⟩
  have ho := degree_bounds phi m ℂ 0 o
  omega

theorem zero_labels_subsingleton {T : Type*} [Group T] (phi : MulAut T) (m : ℕ)
    [Finite (fixedTorus phi m)] : Subsingleton (Labels phi m ℂ 0) := by
  letI := zero_orbits_isEmpty phi m
  constructor
  intro lam mu
  apply Subtype.ext
  funext o
  exact isEmptyElim o

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem linearFull_galois_apply (n : ℕ) (sigma : ℂ ≃ₐ[ℚ] ℂ)
    (lam : LinearLabels F L n) (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    linearFull h hb hJordan hGL F L n (FiniteTorusGaloisLabelsR4.linearLabels F L n sigma lam) g =
      sigma (linearFull h hb hJordan hGL F L n lam g) := by
  by_cases hn : 0 < n
  · simp only [linearFull_pos h hb hJordan hGL F L n hn]
    exact FullGreenCharacterGaloisR5.linearCharacter_galois_apply h hb hJordan F L hGL n hn sigma lam g
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    simp only [linearFull_zero_apply, map_one]

theorem linearFull_cyclotomic_apply (n : ℕ)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (lam : LinearLabels F L n) (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    linearFull h hb hJordan hGL F L n (FiniteTorusCyclotomicLabelsR6.linearLabels F L n sigma lam) g =
      (sigma ((linearFull h hb hJordan hGL F L n lam).closureValue g) : ℂ) := by
  by_cases hn : 0 < n
  · simp only [linearFull_pos h hb hJordan hGL F L n hn]
    exact FullGreenCharacterCyclotomicR6.linearCharacter_galois_apply h hb hJordan F L hGL n hn sigma lam g
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    have hv : (linearFull h hb hJordan hGL F L 0 lam).closureValue g = 1 := by
      apply Subtype.ext
      simp only [Irr.closureValue_coe, linearFull_zero_apply, OneMemClass.coe_one]
    rw [linearFull_zero_apply, hv, map_one, OneMemClass.coe_one]

theorem linearFull_galoisConjugate (n : ℕ)
    (hG : BrauerRealisationInput ((Matrix (Fin n) (Fin n) F)ˣ))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (lam : LinearLabels F L n) :
    linearFull h hb hJordan hGL F L n (FiniteTorusCyclotomicLabelsR6.linearLabels F L n sigma lam) =
      Irr.galoisConjugate hG sigma (linearFull h hb hJordan hGL F L n lam) := by
  apply Irr.ext
  intro g
  rw [Irr.galoisConjugate_apply]
  exact linearFull_cyclotomic_apply h hb hJordan hGL F L n sigma lam g

theorem linearFull_twist (n : ℕ) (ell : Characters (scalarFrobenius F L) 1 ℂ)
    (lam : LinearLabels F L n) :
    linearFull h hb hJordan hGL F L n (FiniteTorusDeterminantLabelsR5.linearLabels F L n ell lam) =
      (linearFull h hb hJordan hGL F L n lam).twist (linearLine F L (Fin n) ell) := by
  by_cases hn : 0 < n
  · simp only [linearFull_pos h hb hJordan hGL F L n hn]
    exact FullGreenCharacterDeterminantR5.linearCharacter_twist h hb hJordan hGL F L n hn ell lam
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    exact (RankZeroCharacterFactorsR6.linearCharacter_unique F _).trans
      (RankZeroCharacterFactorsR6.linearCharacter_unique F _).symm

theorem linearFull_injective (hsep : LinearFormulaInjectivityInput h hb hJordan) (n : ℕ) :
    Function.Injective (linearFull h hb hJordan hGL F L n) := by
  by_cases hn : 0 < n
  · intro lam mu he
    simp only [linearFull_pos h hb hJordan hGL F L n hn] at he
    exact FullGreenCharacterInjectivityR5.linearCharacter_injective h hb hJordan hGL hsep F L n hn he
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    intro lam mu _
    exact (zero_labels_subsingleton (scalarFrobenius F L) (commonLevel 0)).elim lam mu

theorem linearFull_twist_eq_self_iff (hsep : LinearFormulaInjectivityInput h hb hJordan)
    (n : ℕ) (ell : Characters (scalarFrobenius F L) 1 ℂ) (lam : LinearLabels F L n) :
    (linearFull h hb hJordan hGL F L n lam).twist (linearLine F L (Fin n) ell) =
      linearFull h hb hJordan hGL F L n lam ↔
      FiniteTorusDeterminantLabelsR5.linearLabels F L n ell lam = lam := by
  rw [← linearFull_twist]
  exact (linearFull_injective h hb hJordan hGL F L hsep n).eq_iff

theorem linearFull_return_iff (hsep : LinearFormulaInjectivityInput h hb hJordan)
    (n : ℕ) (hG : BrauerRealisationInput ((Matrix (Fin n) (Fin n) F)ˣ))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ell : Characters (scalarFrobenius F L) 1 ℂ) (lam : LinearLabels F L n) :
    Irr.galoisConjugate hG sigma (linearFull h hb hJordan hGL F L n lam) =
      (linearFull h hb hJordan hGL F L n lam).twist (linearLine F L (Fin n) ell) ↔
      FiniteTorusCyclotomicLabelsR6.linearLabels F L n sigma lam =
        FiniteTorusDeterminantLabelsR5.linearLabels F L n ell lam := by
  rw [← linearFull_galoisConjugate, ← linearFull_twist]
  exact (linearFull_injective h hb hJordan hGL F L hsep n).eq_iff
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)

local instance finiteUnitary (n : ℕ) : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

theorem unitaryFull_galois_apply (n : ℕ) (sigma : ℂ ≃ₐ[ℚ] ℂ)
    (lam : UnitaryLabels F L n) (g : standardGU F K hquad n) :
    unitaryFull h hb hJordan hGU F K L hquad e n (FiniteTorusGaloisLabelsR4.unitaryLabels F L n sigma lam) g =
      sigma (unitaryFull h hb hJordan hGU F K L hquad e n lam g) := by
  by_cases hn : 0 < n
  · simp only [unitaryFull_pos h hb hJordan hGU F K L hquad e n hn]
    exact FullGreenCharacterGaloisR5.unitaryCharacter_galois_apply h hb hJordan F K L hquad e hGU n hn sigma lam g
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    simp only [unitaryFull_zero_apply, map_one]

theorem unitaryFull_cyclotomic_apply (n : ℕ)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (lam : UnitaryLabels F L n) (g : standardGU F K hquad n) :
    unitaryFull h hb hJordan hGU F K L hquad e n (FiniteTorusCyclotomicLabelsR6.unitaryLabels F L n sigma lam) g =
      (sigma ((unitaryFull h hb hJordan hGU F K L hquad e n lam).closureValue g) : ℂ) := by
  by_cases hn : 0 < n
  · simp only [unitaryFull_pos h hb hJordan hGU F K L hquad e n hn]
    exact FullGreenCharacterCyclotomicR6.unitaryCharacter_galois_apply h hb hJordan F K L hquad e hGU n hn sigma lam g
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    have hv : (unitaryFull h hb hJordan hGU F K L hquad e 0 lam).closureValue g = 1 := by
      apply Subtype.ext
      simp only [Irr.closureValue_coe, unitaryFull_zero_apply, OneMemClass.coe_one]
    rw [unitaryFull_zero_apply, hv, map_one, OneMemClass.coe_one]

theorem unitaryFull_galoisConjugate (n : ℕ) (hG : BrauerRealisationInput (standardGU F K hquad n))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (lam : UnitaryLabels F L n) :
    unitaryFull h hb hJordan hGU F K L hquad e n (FiniteTorusCyclotomicLabelsR6.unitaryLabels F L n sigma lam) =
      Irr.galoisConjugate hG sigma (unitaryFull h hb hJordan hGU F K L hquad e n lam) := by
  apply Irr.ext
  intro g
  rw [Irr.galoisConjugate_apply]
  exact unitaryFull_cyclotomic_apply h hb hJordan hGU F K L hquad e n sigma lam g

theorem unitaryFull_twist (n : ℕ) (ell : Characters (inverseFrobenius F L) 1 ℂ)
    (lam : UnitaryLabels F L n) :
    unitaryFull h hb hJordan hGU F K L hquad e n (FiniteTorusDeterminantLabelsR5.unitaryLabels F L n ell lam) =
      (unitaryFull h hb hJordan hGU F K L hquad e n lam).twist (unitaryLine F K L hquad e n ell) := by
  by_cases hn : 0 < n
  · simp only [unitaryFull_pos h hb hJordan hGU F K L hquad e n hn]
    exact FullGreenCharacterDeterminantR5.unitaryCharacter_twist h hb hJordan hGU F K L hquad e n hn ell lam
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    exact (RankZeroCharacterFactorsR6.unitaryCharacter_unique F K hquad _).trans
      (RankZeroCharacterFactorsR6.unitaryCharacter_unique F K hquad _).symm

theorem unitaryFull_injective (hsep : UnitaryFormulaInjectivityInput h hb hJordan) (n : ℕ) :
    Function.Injective (unitaryFull h hb hJordan hGU F K L hquad e n) := by
  by_cases hn : 0 < n
  · intro lam mu he
    simp only [unitaryFull_pos h hb hJordan hGU F K L hquad e n hn] at he
    exact FullGreenCharacterInjectivityR5.unitaryCharacter_injective h hb hJordan hGU hsep F K L hquad e n hn he
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    intro lam mu _
    exact (zero_labels_subsingleton (inverseFrobenius F L) (commonLevel 0)).elim lam mu

theorem unitaryFull_twist_eq_self_iff (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
    (n : ℕ) (ell : Characters (inverseFrobenius F L) 1 ℂ) (lam : UnitaryLabels F L n) :
    (unitaryFull h hb hJordan hGU F K L hquad e n lam).twist (unitaryLine F K L hquad e n ell) =
      unitaryFull h hb hJordan hGU F K L hquad e n lam ↔
      FiniteTorusDeterminantLabelsR5.unitaryLabels F L n ell lam = lam := by
  rw [← unitaryFull_twist]
  exact (unitaryFull_injective h hb hJordan hGU F K L hquad e hsep n).eq_iff

theorem unitaryFull_return_iff (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
    (n : ℕ) (hG : BrauerRealisationInput (standardGU F K hquad n))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ell : Characters (inverseFrobenius F L) 1 ℂ) (lam : UnitaryLabels F L n) :
    Irr.galoisConjugate hG sigma (unitaryFull h hb hJordan hGU F K L hquad e n lam) =
      (unitaryFull h hb hJordan hGU F K L hquad e n lam).twist (unitaryLine F K L hquad e n ell) ↔
      FiniteTorusCyclotomicLabelsR6.unitaryLabels F L n sigma lam =
        FiniteTorusDeterminantLabelsR5.unitaryLabels F L n ell lam := by
  rw [← unitaryFull_galoisConjugate, ← unitaryFull_twist]
  exact (unitaryFull_injective h hb hJordan hGU F K L hquad e hsep n).eq_iff
end Unitary
end Feit.GreenAllRankActionsR6
