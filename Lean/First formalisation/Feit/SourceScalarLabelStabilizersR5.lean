import Feit.ActualSourceScalarLabelsR5

/-! The same fixed-psi pairing identifies literal scalar-label stabilizers
with the canonical dual-label stabilizers. Both label actions and their
equivariance have already been proved. This packet uses no character formula,
existence comparison, formula injectivity or exhaustion input. -/

noncomputable section
namespace Feit.SourceScalarLabelStabilizersR5
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ActualSourceScalarLabelsR5

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p) (n : ℕ)

theorem linear_fixed_iff (lam : LinearScalarLabels F L n)
    (c : fixedTorus (scalarFrobenius F L) 1) :
    linearScalarAction F L p ψ n c lam = lam ↔
      FiniteTorusDeterminantLabelsR5.linearLabels F L n
        (linearPairing F L p ψ 1 Nat.one_pos c) (linearLabelsEquiv F L p ψ n lam) =
      linearLabelsEquiv F L p ψ n lam := by
  constructor
  · intro hc
    rw [← linearLabelsEquiv_scalar, hc]
  · intro hc
    apply (linearLabelsEquiv F L p ψ n).injective
    rw [linearLabelsEquiv_scalar, hc]

theorem unitary_fixed_iff (lam : UnitaryScalarLabels F L n)
    (c : fixedTorus (inverseFrobenius F L) 1) :
    unitaryScalarAction F L p ψ n c lam = lam ↔
      FiniteTorusDeterminantLabelsR5.unitaryLabels F L n
        (unitaryPairing F L p ψ 1 Nat.one_pos c) (unitaryLabelsEquiv F L p ψ n lam) =
      unitaryLabelsEquiv F L p ψ n lam := by
  constructor
  · intro hc
    rw [← unitaryLabelsEquiv_scalar, hc]
  · intro hc
    apply (unitaryLabelsEquiv F L p ψ n).injective
    rw [unitaryLabelsEquiv_scalar, hc]

def linearStabilizersEquiv (lam : LinearScalarLabels F L n) :
    {c : fixedTorus (scalarFrobenius F L) 1 // linearScalarAction F L p ψ n c lam = lam} ≃
      {ell : Characters (scalarFrobenius F L) 1 ℂ //
        FiniteTorusDeterminantLabelsR5.linearLabels F L n ell
          (linearLabelsEquiv F L p ψ n lam) = linearLabelsEquiv F L p ψ n lam} :=
  (linearPairing F L p ψ 1 Nat.one_pos).toEquiv.subtypeEquiv
    (linear_fixed_iff F L p ψ n lam)

def unitaryStabilizersEquiv (lam : UnitaryScalarLabels F L n) :
    {c : fixedTorus (inverseFrobenius F L) 1 // unitaryScalarAction F L p ψ n c lam = lam} ≃
      {ell : Characters (inverseFrobenius F L) 1 ℂ //
        FiniteTorusDeterminantLabelsR5.unitaryLabels F L n ell
          (unitaryLabelsEquiv F L p ψ n lam) = unitaryLabelsEquiv F L p ψ n lam} :=
  (unitaryPairing F L p ψ 1 Nat.one_pos).toEquiv.subtypeEquiv
    (unitary_fixed_iff F L p ψ n lam)

@[simp] theorem linearStabilizersEquiv_val (lam : LinearScalarLabels F L n)
    (c : {c : fixedTorus (scalarFrobenius F L) 1 // linearScalarAction F L p ψ n c lam = lam}) :
    (linearStabilizersEquiv F L p ψ n lam c).val =
      linearPairing F L p ψ 1 Nat.one_pos c.val := rfl

@[simp] theorem unitaryStabilizersEquiv_val (lam : UnitaryScalarLabels F L n)
    (c : {c : fixedTorus (inverseFrobenius F L) 1 // unitaryScalarAction F L p ψ n c lam = lam}) :
    (unitaryStabilizersEquiv F L p ψ n lam c).val =
      unitaryPairing F L p ψ 1 Nat.one_pos c.val := rfl

theorem linear_stabilizers_card (lam : LinearScalarLabels F L n) :
    Nat.card {c : fixedTorus (scalarFrobenius F L) 1 // linearScalarAction F L p ψ n c lam = lam} =
      Nat.card {ell : Characters (scalarFrobenius F L) 1 ℂ //
        FiniteTorusDeterminantLabelsR5.linearLabels F L n ell
          (linearLabelsEquiv F L p ψ n lam) = linearLabelsEquiv F L p ψ n lam} :=
  Nat.card_congr (linearStabilizersEquiv F L p ψ n lam)

theorem unitary_stabilizers_card (lam : UnitaryScalarLabels F L n) :
    Nat.card {c : fixedTorus (inverseFrobenius F L) 1 // unitaryScalarAction F L p ψ n c lam = lam} =
      Nat.card {ell : Characters (inverseFrobenius F L) 1 ℂ //
        FiniteTorusDeterminantLabelsR5.unitaryLabels F L n ell
          (unitaryLabelsEquiv F L p ψ n lam) = unitaryLabelsEquiv F L p ψ n lam} :=
  Nat.card_congr (unitaryStabilizersEquiv F L p ψ n lam)

end Feit.SourceScalarLabelStabilizersR5
