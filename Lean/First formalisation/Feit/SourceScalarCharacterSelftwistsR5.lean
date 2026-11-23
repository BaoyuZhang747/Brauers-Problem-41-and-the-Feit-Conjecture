import Feit.SourceScalarLabelStabilizersR5
import Feit.FullGreenCharacterDeterminantR5
import Feit.FullGreenCharacterInjectivityR5

/-! Determinant selftwists of the canonical actual irreducible characters
are exactly the same fixed-psi scalar-label stabilizers. Covariance is proved
in FullGreenCharacterDeterminantR5. The unchanged R4 existence comparison
constructs each actual Irr, and the separately approved formula-injectivity
input supplies the reverse implication. Exhaustion is not used. The scalar
labels remain partition-valued orbits inside the actual n!-level fixed torus;
no ambient semisimple-class or manuscript-support identification is asserted. -/

noncomputable section
namespace Feit.SourceScalarCharacterSelftwistsR5
open FullGreenCharacterFormulaInputR4 FullGreenFormulaCharactersR4
open FullGreenFormulaClassificationInputR5 FullGreenCharacterInjectivityR5
open FullGreenCharacterDeterminantR5 DeterminantTorusCharactersR5
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ActualSourceScalarLabelsR5 SourceScalarLabelStabilizersR5
open NilpotentJordanBasisInputR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n : ℕ) (hn : 0 < n)

include hsep in
theorem linear_dual_selftwist_iff (ell : Characters (scalarFrobenius F L) 1 ℂ)
    (lam : LinearLabels F L n) :
    (linearCharacter h hb hJordan hGL F L n hn lam).twist
        (linearLine F L (Fin n) ell) = linearCharacter h hb hJordan hGL F L n hn lam ↔
      FiniteTorusDeterminantLabelsR5.linearLabels F L n ell lam = lam := by
  rw [← linearCharacter_twist h hb hJordan hGL F L n hn ell lam]
  exact (linearCharacter_injective h hb hJordan hGL hsep F L n hn).eq_iff

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)

include hsep in
theorem linear_scalar_selftwist_iff (lam : LinearScalarLabels F L n)
    (c : fixedTorus (scalarFrobenius F L) 1) :
    (linearCharacter h hb hJordan hGL F L n hn (linearLabelsEquiv F L p ψ n lam)).twist
        (linearLine F L (Fin n) (linearPairing F L p ψ 1 Nat.one_pos c)) =
      linearCharacter h hb hJordan hGL F L n hn (linearLabelsEquiv F L p ψ n lam) ↔
        linearScalarAction F L p ψ n c lam = lam :=
  (linear_dual_selftwist_iff h hb hJordan hGL hsep F L n hn
    (linearPairing F L p ψ 1 Nat.one_pos c) (linearLabelsEquiv F L p ψ n lam)).trans
      (linear_fixed_iff F L p ψ n lam c).symm

def linearSelftwistsEquiv (lam : LinearScalarLabels F L n) :
    {c : fixedTorus (scalarFrobenius F L) 1 // linearScalarAction F L p ψ n c lam = lam} ≃
      {ell : Characters (scalarFrobenius F L) 1 ℂ //
        (linearCharacter h hb hJordan hGL F L n hn (linearLabelsEquiv F L p ψ n lam)).twist
            (linearLine F L (Fin n) ell) =
          linearCharacter h hb hJordan hGL F L n hn (linearLabelsEquiv F L p ψ n lam)} :=
  (linearPairing F L p ψ 1 Nat.one_pos).toEquiv.subtypeEquiv
    (fun c => (linear_scalar_selftwist_iff h hb hJordan hGL hsep F L n hn p ψ lam c).symm)

@[simp] theorem linearSelftwistsEquiv_val (lam : LinearScalarLabels F L n)
    (c : {c : fixedTorus (scalarFrobenius F L) 1 // linearScalarAction F L p ψ n c lam = lam}) :
    (linearSelftwistsEquiv h hb hJordan hGL hsep F L n hn p ψ lam c).val =
      linearPairing F L p ψ 1 Nat.one_pos c.val := rfl

include hsep in
theorem linear_selftwists_card (lam : LinearScalarLabels F L n) :
    Nat.card {c : fixedTorus (scalarFrobenius F L) 1 // linearScalarAction F L p ψ n c lam = lam} =
      Nat.card {ell : Characters (scalarFrobenius F L) 1 ℂ //
        (linearCharacter h hb hJordan hGL F L n hn (linearLabelsEquiv F L p ψ n lam)).twist
            (linearLine F L (Fin n) ell) =
          linearCharacter h hb hJordan hGL F L n hn (linearLabelsEquiv F L p ψ n lam)} :=
  Nat.card_congr (linearSelftwistsEquiv h hb hJordan hGL hsep F L n hn p ψ lam)

include hsep in
/-- The actual GL-to-SL constituent count for this scalar-label parametrization.
No manuscript coset-support or particular rho identification is supplied. -/
theorem linear_constituents_card (lam : LinearScalarLabels F L n) :
    Nat.card {θ : Irr (Matrix.SpecialLinearGroup (Fin n) F) //
      Irr.LiesAbove Matrix.SpecialLinearGroup.toGL θ
        (linearCharacter h hb hJordan hGL F L n hn (linearLabelsEquiv F L p ψ n lam))} =
      Nat.card {c : fixedTorus (scalarFrobenius F L) 1 //
        linearScalarAction F L p ψ n c lam = lam} := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [DeterminantTorusCharactersR5.linear_constituents_card F L (Fin n)]
  exact (linear_selftwists_card h hb hJordan hGL hsep F L n hn p ψ lam).symm
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L) (n : ℕ) (hn : 0 < n)

local instance : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include hsep in
theorem unitary_dual_selftwist_iff (ell : Characters (inverseFrobenius F L) 1 ℂ)
    (lam : UnitaryLabels F L n) :
    (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam).twist
        (unitaryLine F K L hquad e n ell) = unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam ↔
      FiniteTorusDeterminantLabelsR5.unitaryLabels F L n ell lam = lam := by
  rw [← unitaryCharacter_twist h hb hJordan hGU F K L hquad e n hn ell lam]
  exact (unitaryCharacter_injective h hb hJordan hGU hsep F K L hquad e n hn).eq_iff

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)

include hsep in
theorem unitary_scalar_selftwist_iff (lam : UnitaryScalarLabels F L n)
    (c : fixedTorus (inverseFrobenius F L) 1) :
    (unitaryCharacter h hb hJordan hGU F K L hquad e n hn (unitaryLabelsEquiv F L p ψ n lam)).twist
        (unitaryLine F K L hquad e n (unitaryPairing F L p ψ 1 Nat.one_pos c)) =
      unitaryCharacter h hb hJordan hGU F K L hquad e n hn (unitaryLabelsEquiv F L p ψ n lam) ↔
        unitaryScalarAction F L p ψ n c lam = lam :=
  (unitary_dual_selftwist_iff h hb hJordan hGU hsep F K L hquad e n hn
    (unitaryPairing F L p ψ 1 Nat.one_pos c) (unitaryLabelsEquiv F L p ψ n lam)).trans
      (unitary_fixed_iff F L p ψ n lam c).symm

def unitarySelftwistsEquiv (lam : UnitaryScalarLabels F L n) :
    {c : fixedTorus (inverseFrobenius F L) 1 // unitaryScalarAction F L p ψ n c lam = lam} ≃
      {ell : Characters (inverseFrobenius F L) 1 ℂ //
        (unitaryCharacter h hb hJordan hGU F K L hquad e n hn (unitaryLabelsEquiv F L p ψ n lam)).twist
            (unitaryLine F K L hquad e n ell) =
          unitaryCharacter h hb hJordan hGU F K L hquad e n hn (unitaryLabelsEquiv F L p ψ n lam)} :=
  (unitaryPairing F L p ψ 1 Nat.one_pos).toEquiv.subtypeEquiv
    (fun c => (unitary_scalar_selftwist_iff h hb hJordan hGU hsep F K L hquad e n hn p ψ lam c).symm)

@[simp] theorem unitarySelftwistsEquiv_val (lam : UnitaryScalarLabels F L n)
    (c : {c : fixedTorus (inverseFrobenius F L) 1 // unitaryScalarAction F L p ψ n c lam = lam}) :
    (unitarySelftwistsEquiv h hb hJordan hGU hsep F K L hquad e n hn p ψ lam c).val =
      unitaryPairing F L p ψ 1 Nat.one_pos c.val := rfl

include hsep in
theorem unitary_selftwists_card (lam : UnitaryScalarLabels F L n) :
    Nat.card {c : fixedTorus (inverseFrobenius F L) 1 // unitaryScalarAction F L p ψ n c lam = lam} =
      Nat.card {ell : Characters (inverseFrobenius F L) 1 ℂ //
        (unitaryCharacter h hb hJordan hGU F K L hquad e n hn (unitaryLabelsEquiv F L p ψ n lam)).twist
            (unitaryLine F K L hquad e n ell) =
          unitaryCharacter h hb hJordan hGU F K L hquad e n hn (unitaryLabelsEquiv F L p ψ n lam)} :=
  Nat.card_congr (unitarySelftwistsEquiv h hb hJordan hGU hsep F K L hquad e n hn p ψ lam)

include hsep in
/-- The actual GU-to-SU constituent count, retaining the same embedding e. -/
theorem unitary_constituents_card (lam : UnitaryScalarLabels F L n) :
    Nat.card {θ : Irr (standardSU F K hquad n) //
      Irr.LiesAbove (toGU F K hquad n) θ
        (unitaryCharacter h hb hJordan hGU F K L hquad e n hn (unitaryLabelsEquiv F L p ψ n lam))} =
      Nat.card {c : fixedTorus (inverseFrobenius F L) 1 //
        unitaryScalarAction F L p ψ n c lam = lam} := by
  rw [DeterminantTorusCharactersR5.unitary_constituents_card F K L hquad e n hn]
  exact (unitary_selftwists_card h hb hJordan hGU hsep F K L hquad e n hn p ψ lam).symm
end Unitary

end Feit.SourceScalarCharacterSelftwistsR5
