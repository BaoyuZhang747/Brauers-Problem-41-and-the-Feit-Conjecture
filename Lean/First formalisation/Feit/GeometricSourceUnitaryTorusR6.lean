import Feit.GeometricSourceUnitaryCycleMatrixR6
import Feit.FiniteUnitaryEvenCycleR6
import Feit.OddUnitaryStandardEmbeddingR6
import Feit.ActualSourceScalarLabelsR5

/-! Concrete actual odd/even cycle assembly. The odd trace-form factor
uses the separately registered universal finite Hermitian classification
(Grove Theorem 10.3); no factor existence or isometry is postulated.

Actual unitary cycle matrices, with even factors given by paired regular
multiplication and odd factors by the genuine trace-Hermitian action.
The same embedding e and original norm-inflated torus character are kept.
No algebraic maximality or geometric-character identification is claimed. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.GeometricSourceUnitaryTorusR6
open GeometricSourceTorusTermsR6 FiniteTorusCharacterFourierR3
open FiniteTorusDualLabelsR3 FiniteUnitaryEigenKernelProfilesR3
open CenteredStandardUnitaryGroupR3

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)

private def castHom (r s : ℕ) (hrs : r = s)
    (f : fixedTorus (inverseFrobenius F L) r →* standardGU F K hquad r) :
    fixedTorus (inverseFrobenius F L) s →* standardGU F K hquad s := by
  subst s
  exact f

private theorem castHom_injective (r s : ℕ) (hrs : r = s)
    (f : fixedTorus (inverseFrobenius F L) r →* standardGU F K hquad r)
    (hf : Function.Injective f) : Function.Injective (castHom F K L hquad r s hrs f) := by
  subst s
  exact hf

private theorem castHom_norm (r s : ℕ) (hrs : r = s)
    (f : fixedTorus (inverseFrobenius F L) r →* standardGU F K hquad r)
    (hf : ∀ x, DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e
      (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad r (f x)) =
        ScalarTorusNormDivisorsR3.normTo (inverseFrobenius F L) r 1 (one_dvd r) x)
    (x : fixedTorus (inverseFrobenius F L) s) :
    DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e
      (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad s
        (castHom F K L hquad r s hrs f x)) =
      ScalarTorusNormDivisorsR3.normTo (inverseFrobenius F L) s 1 (one_dvd s) x := by
  subst s
  exact hf x

private theorem half_pos (r : ℕ) (hr : 0 < r) (he : Even r) : 0 < r / 2 := by
  have hh := Nat.two_mul_div_two_of_even he
  omega

variable (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)

def factor (r : ℕ) (hr : 0 < r) :
    fixedTorus (inverseFrobenius F L) r →* standardGU F K hquad r :=
  if ho : Odd r then
    OddUnitaryStandardEmbeddingR6.embedding F K L hquad e r hr ho hGrove
  else
    castHom F K L hquad (2 * (r / 2)) r
      (Nat.two_mul_div_two_of_even (Nat.not_odd_iff_even.mp ho))
      (FiniteUnitaryEvenCycleR6.embedding F K L hquad e (r / 2)
        (half_pos r hr (Nat.not_odd_iff_even.mp ho)))

theorem factor_injective (r : ℕ) (hr : 0 < r) :
    Function.Injective (factor F K L hquad e hGrove r hr) := by
  unfold factor
  split_ifs with ho
  · exact OddUnitaryStandardEmbeddingR6.embedding_injective F K L hquad e r hr ho hGrove
  · exact castHom_injective F K L hquad _ _ _ _
      (FiniteUnitaryEvenCycleR6.embedding_injective F K L hquad e _ _)

theorem factor_norm (r : ℕ) (hr : 0 < r)
    (x : fixedTorus (inverseFrobenius F L) r) :
    DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e
      (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad r
        (factor F K L hquad e hGrove r hr x)) =
      ScalarTorusNormDivisorsR3.normTo (inverseFrobenius F L) r 1 (one_dvd r) x := by
  unfold factor
  split_ifs with ho
  · apply Subtype.ext
    rw [DeterminantScalarTorusR5.unitaryUnitsEquiv_val]
    exact OddUnitaryStandardEmbeddingR6.determinant_torusNorm F K L hquad e r hr ho hGrove x
  · exact castHom_norm F K L hquad e _ _ _ _
      (FiniteUnitaryEvenCycleR6.determinant_torusNorm F K L hquad e _ _) x

variable (n : ℕ) (mu : UnitaryLabels F L n)

def factors (c : Cycle (inverseFrobenius F L) (commonLevel n) n mu) :
    fixedTorus (inverseFrobenius F L)
      (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c) →*
      standardGU F K hquad (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c) :=
  factor F K L hquad e hGrove _
    (cycleDegree_pos (inverseFrobenius F L) (commonLevel n) n mu c)

theorem factors_injective (c : Cycle (inverseFrobenius F L) (commonLevel n) n mu) :
    Function.Injective (factors F K L hquad e hGrove n mu c) :=
  factor_injective F K L hquad e hGrove _ _

def embedding : Torus (inverseFrobenius F L) (commonLevel n) n mu →*
    standardGU F K hquad n :=
  GeometricSourceUnitaryCycleMatrixR6.embedding F K L hquad n mu
    (factors F K L hquad e hGrove n mu)

theorem embedding_injective : Function.Injective (embedding F K L hquad e hGrove n mu) :=
  GeometricSourceUnitaryCycleMatrixR6.embedding_injective F K L hquad n mu _
    (factors_injective F K L hquad e hGrove n mu)

theorem determinant_norm (x : Torus (inverseFrobenius F L) (commonLevel n) n mu) :
    DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e
      (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad n
        (embedding F K L hquad e hGrove n mu x)) =
      ∏ c, ScalarTorusNormDivisorsR3.normTo (inverseFrobenius F L)
        (cycleDegree (inverseFrobenius F L) (commonLevel n) n mu c) 1 (one_dvd _) (x c) :=
  GeometricSourceUnitaryCycleMatrixR6.embedding_norm F K L hquad n mu _ e
    (fun c x => factor_norm F K L hquad e hGrove _ _ x) x

abbrev imageSubgroup : Subgroup (standardGU F K hquad n) :=
  (embedding F K L hquad e hGrove n mu).range

def imageEquiv : Torus (inverseFrobenius F L) (commonLevel n) n mu ≃*
    imageSubgroup F K L hquad e hGrove n mu :=
  GeometricSourceUnitaryCycleMatrixR6.imageEquiv F K L hquad n mu _
    (factors_injective F K L hquad e hGrove n mu)

theorem imageEquiv_val (x : Torus (inverseFrobenius F L) (commonLevel n) n mu) :
    (imageEquiv F K L hquad e hGrove n mu x).val =
      embedding F K L hquad e hGrove n mu x := rfl

def character : imageSubgroup F K L hquad e hGrove n mu →* ℂˣ :=
  GeometricSourceUnitaryCycleMatrixR6.character F K L hquad n mu _
    (factors_injective F K L hquad e hGrove n mu)

theorem character_original (x : Torus (inverseFrobenius F L) (commonLevel n) n mu) :
    character F K L hquad e hGrove n mu (imageEquiv F K L hquad e hGrove n mu x) =
      torusCharacter L (inverseFrobenius F L) (-(Nat.card F : ℤ))
        (FiniteFrobeniusPowerTransformR3.unitary_apply F L)
        (FiniteDualOrbitPowersR3.unitary_power_conditions F)
        (commonLevel n) (commonLevel_pos n) n mu x :=
  GeometricSourceUnitaryCycleMatrixR6.character_original F K L hquad n mu _ _ x

theorem source_profile_character (p : ℕ) [Fact p.Prime] [CharP L p]
    (psi : SourceFiniteFieldConventionR5.Convention L p)
    (lam : ActualSourceScalarLabelsR5.UnitaryScalarLabels F L n)
    (gamma : Profile (inverseFrobenius F L) (commonLevel n) n
      (ActualSourceScalarLabelsR5.unitaryLabelsEquiv F L p psi n lam)) :
    let mu := profileLabel (inverseFrobenius F L) (commonLevel n) n
      (ActualSourceScalarLabelsR5.unitaryLabelsEquiv F L p psi n lam) gamma
    ∀ x : Torus (inverseFrobenius F L) (commonLevel n) n mu,
      character F K L hquad e hGrove n mu (imageEquiv F K L hquad e hGrove n mu x) =
        torusCharacter L (inverseFrobenius F L) (-(Nat.card F : ℤ))
          (FiniteFrobeniusPowerTransformR3.unitary_apply F L)
          (FiniteDualOrbitPowersR3.unitary_power_conditions F)
          (commonLevel n) (commonLevel_pos n) n mu x := by
  intro mu x
  exact character_original F K L hquad e hGrove n mu x

end Feit.GeometricSourceUnitaryTorusR6
