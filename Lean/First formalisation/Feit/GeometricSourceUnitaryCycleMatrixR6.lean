import Feit.GeometricSourceTorusTermsR6
import Feit.StandardUnitaryBlockEmbeddingR6
import Feit.DeterminantScalarTorusR5
import Feit.ScalarTorusNormDivisorsR3

/-! Actual identity-Gram GU block aggregation for a cycle profile. The
factor homomorphisms are explicit structural data; their existence, and
especially the odd-cycle standardization, is not assumed as a published
input or asserted here. Injective factors yield an actual subgroup with
the unchanged original norm-inflated torus character. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.GeometricSourceUnitaryCycleMatrixR6
open GeometricSourceTorusTermsR6 FiniteTorusCharacterFourierR3
open FiniteTorusDualLabelsR3 FiniteUnitaryEigenKernelProfilesR3
open CenteredStandardUnitaryGroupR3

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K = 2) (n : ℕ) (mu : UnitaryLabels F L n)
  (ρ : ∀ c : Cycle (inverseFrobenius F L) (commonLevel n) n mu,
    fixedTorus (inverseFrobenius F L)
      (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c) →*
        standardGU F K hquad (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c))

def factorHom : Torus (inverseFrobenius F L) (commonLevel n) n mu →*
    (∀ c : Cycle (inverseFrobenius F L) (commonLevel n) n mu,
      standardGU F K hquad (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c)) where
  toFun x c := ρ c (x c)
  map_one' := by funext c; exact map_one (ρ c)
  map_mul' x y := by funext c; exact map_mul (ρ c) (x c) (y c)

def embedding : Torus (inverseFrobenius F L) (commonLevel n) n mu →*
    standardGU F K hquad n :=
  (StandardUnitaryBlockEmbeddingR6.embedding F K hquad
    (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu) n
    (sum_cycleDegree (inverseFrobenius F L) (commonLevel n) n mu)).comp
      (factorHom F K L hquad n mu ρ)

theorem embedding_injective (hρ : ∀ c, Function.Injective (ρ c)) :
    Function.Injective (embedding F K L hquad n mu ρ) := by
  apply (StandardUnitaryBlockEmbeddingR6.embedding_injective F K hquad _ n _).comp
  intro x y he
  funext c
  exact hρ c (congrFun he c)

theorem embedding_det (x : Torus (inverseFrobenius F L) (commonLevel n) n mu) :
    StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad n
      (embedding F K L hquad n mu ρ x) =
        ∏ c, StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad
          (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c) (ρ c (x c)) :=
  StandardUnitaryBlockEmbeddingR6.embedding_det F K hquad _ n _ _

theorem embedding_norm (e : K →ₐ[F] L)
    (hdet : ∀ c x, DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e
      (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad
        (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c) (ρ c x)) =
          ScalarTorusNormDivisorsR3.normTo (inverseFrobenius F L)
            (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c) 1 (one_dvd _) x)
    (x : Torus (inverseFrobenius F L) (commonLevel n) n mu) :
    DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e
      (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad n
        (embedding F K L hquad n mu ρ x)) =
      ∏ c, ScalarTorusNormDivisorsR3.normTo (inverseFrobenius F L)
        (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c) 1 (one_dvd _) (x c) := by
  rw [embedding_det, map_prod]
  exact Finset.prod_congr rfl (fun c _ => hdet c (x c))

abbrev imageSubgroup : Subgroup (standardGU F K hquad n) :=
  (embedding F K L hquad n mu ρ).range

def imageEquiv (hρ : ∀ c, Function.Injective (ρ c)) :
    Torus (inverseFrobenius F L) (commonLevel n) n mu ≃* imageSubgroup F K L hquad n mu ρ :=
  MulEquiv.ofBijective (embedding F K L hquad n mu ρ).rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr (embedding_injective F K L hquad n mu ρ hρ),
      MonoidHom.rangeRestrict_surjective _⟩

theorem imageEquiv_val (hρ : ∀ c, Function.Injective (ρ c))
    (x : Torus (inverseFrobenius F L) (commonLevel n) n mu) :
    (imageEquiv F K L hquad n mu ρ hρ x).val = embedding F K L hquad n mu ρ x := rfl

variable [IsAlgClosed L]

def character (hρ : ∀ c, Function.Injective (ρ c)) : imageSubgroup F K L hquad n mu ρ →* ℂˣ :=
  (torusCharacter L (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (FiniteFrobeniusPowerTransformR3.unitary_apply F L)
    (FiniteDualOrbitPowersR3.unitary_power_conditions F)
    (commonLevel n) (commonLevel_pos n) n mu).comp
      (imageEquiv F K L hquad n mu ρ hρ).symm.toMonoidHom

theorem character_original (hρ : ∀ c, Function.Injective (ρ c))
    (x : Torus (inverseFrobenius F L) (commonLevel n) n mu) :
    character F K L hquad n mu ρ hρ (imageEquiv F K L hquad n mu ρ hρ x) =
      torusCharacter L (inverseFrobenius F L) (-(Nat.card F : ℤ))
        (FiniteFrobeniusPowerTransformR3.unitary_apply F L)
        (FiniteDualOrbitPowersR3.unitary_power_conditions F)
        (commonLevel n) (commonLevel_pos n) n mu x := by
  change (torusCharacter L (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (FiniteFrobeniusPowerTransformR3.unitary_apply F L)
    (FiniteDualOrbitPowersR3.unitary_power_conditions F)
    (commonLevel n) (commonLevel_pos n) n mu)
      ((imageEquiv F K L hquad n mu ρ hρ).symm
        (imageEquiv F K L hquad n mu ρ hρ x)) = _
  rw [MulEquiv.symm_apply_apply]

end Feit.GeometricSourceUnitaryCycleMatrixR6
