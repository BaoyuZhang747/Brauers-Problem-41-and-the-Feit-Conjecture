import Feit.FiniteDualGreenCyclotomicR6
import Feit.FullGreenFormulaCharactersR4

/-! Actual GL/GU irreducible characters under the manuscript's Qab
coefficient automorphisms. The fixed formula is evaluated over Qab and
transported through its actual embedding, so covariance is proved from
the literal Fourier--Schur expression. No upper Brauer realization input,
complex-automorphism extension, or desired covariance premise is used. -/

noncomputable section
namespace Feit.FullGreenCharacterCyclotomicR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaCharactersR4
open FiniteTorusDualLabelsR3 FiniteTorusCyclotomicLabelsR6
open FiniteDualGreenCyclotomicR6 FiniteGreenMatrixValuesR3
open FinitePrimaryBasisIndicesR3
open NilpotentJordanBasisInputR3 CenteredStandardUnitaryGroupR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

omit [IsAlgClosed L] in
theorem linearLabels_cast {n m : ℕ} (hnm : n = m)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (lam : LinearLabels F L n) :
    cast (congrArg (LinearLabels F L) hnm) (linearLabels F L n σ lam) =
      linearLabels F L m σ (cast (congrArg (LinearLabels F L) hnm) lam) := by
  subst m
  rfl

variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (n : ℕ) (hn : 0 < n) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
  (lam : LinearLabels F L n)

theorem linearCharacter_galois_apply (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    linearCharacter h hb hJordan hGL F L n hn (linearLabels F L n σ lam) g =
      (σ ((linearCharacter h hb hJordan hGL F L n hn lam).closureValue g) : ℂ) := by
  change FiniteDualGreenMatrixValuesR4.linearValueN h hb F L hJordan n
    (linearLabels F L n σ lam) g = _
  unfold FiniteDualGreenMatrixValuesR4.linearValueN
  rw [linearLabels_cast F L (Fintype.card_fin n).symm]
  exact linearCoordinate_action F L (Fintype.card (Fin n)) h hb σ _
    (linearIndex F L hJordan g) _ (Irr.closureValue_coe _ g)

theorem linearCharacter_closure_galois (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    (linearCharacter h hb hJordan hGL F L n hn (linearLabels F L n σ lam)).closureValue g =
      σ ((linearCharacter h hb hJordan hGL F L n hn lam).closureValue g) := by
  apply Subtype.ext
  rw [Irr.closureValue_coe]
  exact linearCharacter_galois_apply h hb hJordan F L hGL n hn σ lam g

end Linear

section Unitary
variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (n : ℕ) (hn : 0 < n) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
  (lam : UnitaryLabels F L n)

local instance : Finite (standardGU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

theorem unitaryCharacter_galois_apply (g : standardGU F K hquad n) :
    unitaryCharacter h hb hJordan hGU F K L hquad e n hn
        (unitaryLabels F L n σ lam) g =
      (σ ((unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam).closureValue g) : ℂ) :=
  unitaryCoordinate_action F L n h hb σ lam
    (standardIndex F K L hquad e hJordan n g) _ (Irr.closureValue_coe _ g)

theorem unitaryCharacter_closure_galois (g : standardGU F K hquad n) :
    (unitaryCharacter h hb hJordan hGU F K L hquad e n hn
      (unitaryLabels F L n σ lam)).closureValue g =
      σ ((unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam).closureValue g) := by
  apply Subtype.ext
  rw [Irr.closureValue_coe]
  exact unitaryCharacter_galois_apply h hb hJordan F K L hquad e hGU n hn σ lam g

end Unitary
end Feit.FullGreenCharacterCyclotomicR6
