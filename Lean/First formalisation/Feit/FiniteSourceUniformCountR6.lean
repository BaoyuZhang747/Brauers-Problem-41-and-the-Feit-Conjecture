import Feit.FiniteSourceUniformStabilizerR6
import Feit.OrdinaryUniformActualLabelsR6
import Feit.SourceScalarCharacterSelftwistsR5

/-! The gcd count for the actual uniform source label and its canonical
irreducible character. Character existence and formula injectivity remain
separate explicit published inputs. Identifying this canonical character
with the manuscript's geometric rho is a separate obligation. -/

noncomputable section
namespace Feit.FiniteSourceUniformCountR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open ActualSourceScalarLabelsR5 FiniteSourceUniformStabilizerR6
open FiniteTorusCharacterFourierR3 FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FullGreenCharacterFormulaInputR4 FullGreenFormulaCharactersR4
open FullGreenFormulaClassificationInputR5 NilpotentJordanBasisInputR3
open CenteredStandardSpecialUnitaryR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ) (a : ℕ) (ha : 0 < a)

theorem linear_scalar_fixed_iff (hstable : Stable (scalarFrobenius F L) k lam)
    (c : fixedTorus (scalarFrobenius F L) 1) :
    linearScalarAction F L p ψ (rank k a) c
      (linearScalarLabel F L p ψ k hkp lam a ha hstable) =
        linearScalarLabel F L p ψ k hkp lam a ha hstable ↔ c.val ^ k = 1 :=
  uniform_scalar_fixed_iff F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) k hkp lam hstable a ha c

theorem unitary_scalar_fixed_iff (hstable : Stable (inverseFrobenius F L) k lam)
    (c : fixedTorus (inverseFrobenius F L) 1) :
    unitaryScalarAction F L p ψ (rank k a) c
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable) =
        unitaryScalarLabel F L p ψ k hkp lam a ha hstable ↔ c.val ^ k = 1 :=
  uniform_scalar_fixed_iff F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) k hkp lam hstable a ha c

theorem linear_stabilizers_card (hstable : Stable (scalarFrobenius F L) k lam) :
    Nat.card {c : fixedTorus (scalarFrobenius F L) 1 //
      linearScalarAction F L p ψ (rank k a) c
        (linearScalarLabel F L p ψ k hkp lam a ha hstable) =
          linearScalarLabel F L p ψ k hkp lam a ha hstable} =
        Nat.gcd k (Nat.card F - 1) := by
  exact (Nat.card_congr (uniformStabilizersEquiv F L p ψ (scalarFrobenius F L)
    (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
    k hkp lam hstable a ha)).trans
      (FiniteSourceRootIntersectionR6.linear_rootIntersection_card L F p ψ k)

theorem unitary_stabilizers_card (hstable : Stable (inverseFrobenius F L) k lam) :
    Nat.card {c : fixedTorus (inverseFrobenius F L) 1 //
      unitaryScalarAction F L p ψ (rank k a) c
        (unitaryScalarLabel F L p ψ k hkp lam a ha hstable) =
          unitaryScalarLabel F L p ψ k hkp lam a ha hstable} =
        Nat.gcd k (Nat.card F + 1) := by
  exact (Nat.card_congr (uniformStabilizersEquiv F L p ψ (inverseFrobenius F L)
    (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    k hkp lam hstable a ha)).trans
      (FiniteSourceRootIntersectionR6.unitary_rootIntersection_card L F p ψ k)

end Feit.FiniteSourceUniformCountR6

namespace Feit.FiniteSourceUniformCountR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaCharactersR4
open FullGreenFormulaClassificationInputR5 NilpotentJordanBasisInputR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ) (a : ℕ) (ha : 0 < a)
  (hstable : Stable (scalarFrobenius F L) k lam)

include hsep in
theorem linear_constituents_card :
    Nat.card {θ : Irr (Matrix.SpecialLinearGroup (Fin (rank k a)) F) //
      Irr.LiesAbove Matrix.SpecialLinearGroup.toGL θ
        (linearCharacter h hb hJordan hGL F L (rank k a) (rank_pos ha)
          (linearDualLabel F L p ψ k hkp lam a ha hstable))} =
      Nat.gcd k (Nat.card F - 1) := by
  unfold linearDualLabel
  rw [SourceScalarCharacterSelftwistsR5.linear_constituents_card
    h hb hJordan hGL hsep F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)]
  exact linear_stabilizers_card F L p ψ k hkp lam a ha hstable
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ) (a : ℕ) (ha : 0 < a)
  (hstable : Stable (inverseFrobenius F L) k lam)

local instance : Finite (standardSU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include hsep in
theorem unitary_constituents_card :
    Nat.card {θ : Irr (standardSU F K hquad (rank k a)) //
      Irr.LiesAbove (toGU F K hquad (rank k a)) θ
        (unitaryCharacter h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha)
          (unitaryDualLabel F L p ψ k hkp lam a ha hstable))} =
      Nat.gcd k (Nat.card F + 1) := by
  unfold unitaryDualLabel
  rw [SourceScalarCharacterSelftwistsR5.unitary_constituents_card
    h hb hJordan hGU hsep F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)]
  exact unitary_stabilizers_card F L p ψ k hkp lam a ha hstable
end Unitary

end Feit.FiniteSourceUniformCountR6
