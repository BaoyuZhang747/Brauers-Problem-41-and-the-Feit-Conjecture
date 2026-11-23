import Feit.GeometricSourceScalarFactorsR7
import Feit.GeometricSourceLinearTorusR6
import Feit.GeometricSourceUnitaryTorusR6

/-! The actual finite GL and GU embedded profile characters are evaluated
by the constructed SAME-psi scalar factors. The original embeddings,
including the fixed quadratic embedding and the odd-unitary isometry,
are unchanged. No comparison with a Deligne--Lusztig column is asserted. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.GeometricSourceEmbeddedScalarCharactersR7
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open GeometricSourceTorusTermsR6 GeometricSourceScalarFactorsR7
open ActualSourceScalarLabelsR5 FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)

theorem linear_character_pairings (n : ℕ) (mu : LinearLabels F L n)
    (x : Torus (scalarFrobenius F L) (commonLevel n) n mu) :
    GeometricSourceLinearTorusR6.character F L n mu
      (GeometricSourceLinearTorusR6.imageEquiv F L n mu x) =
      ∏ c : Cycle (scalarFrobenius F L) (commonLevel n) n mu,
        linearPairing F L p ψ _ (cycleDegree_pos _ _ _ mu c)
          (factorScalar F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
            (linear_power F L) (linear_cast_zero F L)
            (FiniteDualOrbitPowersR3.linear_power_conditions F)
            (commonLevel n) (commonLevel_pos n) n mu c) (x c) := by
  rw [GeometricSourceLinearTorusR6.character_original]
  exact torusCharacter_pairings F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L)
    (FiniteDualOrbitPowersR3.linear_power_conditions F)
    (commonLevel n) (commonLevel_pos n) n mu x

theorem unitary_character_pairings (K : Type*) [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
    (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
    (n : ℕ) (mu : UnitaryLabels F L n)
    (x : Torus (inverseFrobenius F L) (commonLevel n) n mu) :
    GeometricSourceUnitaryTorusR6.character F K L hquad e hGrove n mu
      (GeometricSourceUnitaryTorusR6.imageEquiv F K L hquad e hGrove n mu x) =
      ∏ c : Cycle (inverseFrobenius F L) (commonLevel n) n mu,
        unitaryPairing F L p ψ _ (cycleDegree_pos _ _ _ mu c)
          (factorScalar F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
            (unitary_power F L) (unitary_cast_zero F L)
            (FiniteDualOrbitPowersR3.unitary_power_conditions F)
            (commonLevel n) (commonLevel_pos n) n mu c) (x c) := by
  rw [GeometricSourceUnitaryTorusR6.character_original]
  exact torusCharacter_pairings F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L)
    (FiniteDualOrbitPowersR3.unitary_power_conditions F)
    (commonLevel n) (commonLevel_pos n) n mu x

end Feit.GeometricSourceEmbeddedScalarCharactersR7
