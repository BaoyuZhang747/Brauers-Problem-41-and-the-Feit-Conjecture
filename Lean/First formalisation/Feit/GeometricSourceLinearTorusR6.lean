import Feit.GeometricSourceCycleMatrixR6
import Feit.FiniteFrobeniusRegularCarrierR6
import Feit.ActualSourceScalarLabelsR5

/-! The actual split cycle torus inside GL(Fin n,F): each factor acts by
multiplication on its literal Frobenius fixed subfield of the same L.
The determinant is the product of the actual finite torus norms, and the
original minimal-character norm product is transported without changing
its values. The final specialization retains the original psi-labelled
cycle profile. No maximality, Deligne--Lusztig or geometric-rho comparison
is asserted. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.GeometricSourceLinearTorusR6
open GeometricSourceTorusTermsR6 FiniteTorusCharacterFourierR3
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteTorusMinimalCharacterR3 FiniteTorusNormR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n : ℕ) (mu : LinearLabels F L n)

def factors (c : Cycle (scalarFrobenius F L) (commonLevel n) n mu) :
    fixedTorus (scalarFrobenius F L)
      (cycleDegree (scalarFrobenius F L) (commonLevel n) n mu c) →*
        Matrix.GeneralLinearGroup
          (Fin (cycleDegree (scalarFrobenius F L) (commonLevel n) n mu c)) F :=
  FiniteFrobeniusRegularCarrierR6.embedding F L _
    (cycleDegree_pos (scalarFrobenius F L) (commonLevel n) n mu c)

theorem factors_injective (c : Cycle (scalarFrobenius F L) (commonLevel n) n mu) :
    Function.Injective (factors F L n mu c) :=
  FiniteFrobeniusRegularCarrierR6.embedding_injective F L _ _

def embedding : Torus (scalarFrobenius F L) (commonLevel n) n mu →*
    Matrix.GeneralLinearGroup (Fin n) F :=
  GeometricSourceCycleMatrixR6.embedding (scalarFrobenius F L) (commonLevel n) n mu F
    (factors F L n mu)

theorem embedding_injective : Function.Injective (embedding F L n mu) :=
  GeometricSourceCycleMatrixR6.embedding_injective _ _ _ _ _ _
    (factors_injective F L n mu)

theorem determinant_norm (x : Torus (scalarFrobenius F L) (commonLevel n) n mu) :
    DeterminantScalarTorusR5.linearUnitsEquiv F L
      (Matrix.GeneralLinearGroup.det (embedding F L n mu x)) =
        ∏ c : Cycle (scalarFrobenius F L) (commonLevel n) n mu,
          ScalarTorusNormDivisorsR3.normTo (scalarFrobenius F L)
            (cycleDegree (scalarFrobenius F L) (commonLevel n) n mu c) 1
            (one_dvd _) (x c) := by
  rw [embedding, GeometricSourceCycleMatrixR6.embedding_det, map_prod]
  apply Finset.prod_congr rfl
  intro c _
  exact FiniteFrobeniusRegularCarrierR6.determinant_torusNorm F L _ _ (x c)

abbrev imageSubgroup : Subgroup (Matrix.GeneralLinearGroup (Fin n) F) :=
  (embedding F L n mu).range

def imageEquiv : Torus (scalarFrobenius F L) (commonLevel n) n mu ≃*
    imageSubgroup F L n mu :=
  GeometricSourceCycleMatrixR6.imageEquiv _ _ _ _ _ _ (factors_injective F L n mu)

theorem imageEquiv_val (x : Torus (scalarFrobenius F L) (commonLevel n) n mu) :
    (imageEquiv F L n mu x).val = embedding F L n mu x := rfl

def character : imageSubgroup F L n mu →* ℂˣ :=
  GeometricSourceCycleMatrixR6.transportCharacter _ _ _ _ _ _ (factors_injective F L n mu)
    (torusCharacter L (scalarFrobenius F L) (Nat.card F : ℤ)
      (ActualSourceScalarLabelsR5.linear_power F L)
      (FiniteDualOrbitPowersR3.linear_power_conditions F)
      (commonLevel n) (commonLevel_pos n) n mu)

theorem character_original (x : Torus (scalarFrobenius F L) (commonLevel n) n mu) :
    character F L n mu (imageEquiv F L n mu x) =
      torusCharacter L (scalarFrobenius F L) (Nat.card F : ℤ)
        (ActualSourceScalarLabelsR5.linear_power F L)
        (FiniteDualOrbitPowersR3.linear_power_conditions F)
        (commonLevel n) (commonLevel_pos n) n mu x :=
  GeometricSourceCycleMatrixR6.transportCharacter_apply _ _ _ _ _ _ _ _ _

theorem character_norm_values (x : Torus (scalarFrobenius F L) (commonLevel n) n mu) :
    character F L n mu (imageEquiv F L n mu x) =
      ∏ c, minimalCharacter L (scalarFrobenius F L) (Nat.card F : ℤ)
        (ActualSourceScalarLabelsR5.linear_power F L)
        (FiniteDualOrbitPowersR3.linear_power_conditions F)
        (commonLevel n) (commonLevel_pos n) n c.1
          (norm (scalarFrobenius F L)
            (FiniteTorusDualLabelsR3.degree (scalarFrobenius F L) (commonLevel n) ℂ n c.1)
            (cycleLength (scalarFrobenius F L) (commonLevel n) n mu c) (x c)) :=
  character_original F L n mu x

theorem source_profile_character (p : ℕ) [Fact p.Prime] [CharP L p]
    (ψ : SourceFiniteFieldConventionR5.Convention L p)
    (lam : ActualSourceScalarLabelsR5.LinearScalarLabels F L n)
    (gamma : Profile (scalarFrobenius F L) (commonLevel n) n
      (ActualSourceScalarLabelsR5.linearLabelsEquiv F L p ψ n lam)) :
    let mu := profileLabel (scalarFrobenius F L) (commonLevel n) n
      (ActualSourceScalarLabelsR5.linearLabelsEquiv F L p ψ n lam) gamma
    ∀ x : Torus (scalarFrobenius F L) (commonLevel n) n mu,
      character F L n mu (imageEquiv F L n mu x) =
        torusCharacter L (scalarFrobenius F L) (Nat.card F : ℤ)
          (ActualSourceScalarLabelsR5.linear_power F L)
          (FiniteDualOrbitPowersR3.linear_power_conditions F)
          (commonLevel n) (commonLevel_pos n) n mu x := by
  intro mu x
  exact character_original F L n mu x

end Feit.GeometricSourceLinearTorusR6
