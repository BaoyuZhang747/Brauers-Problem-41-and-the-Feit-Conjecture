import Feit.CenteredUnitaryCorrectedGroupsR3
import Feit.CenteredUnitaryFrobeniusTransportR3

/-! The corrected coefficient automorphism preserves the actual U2 trace
character and its unique Heisenberg irreducible on U1. The form correction
is the constructed norm-lift matrix. The concrete p-power endpoint derives
the field diagram and supplies no character-invariance premise. -/

noncomputable section
namespace Feit.CenteredUnitaryCorrectedCharactersR3
open CenteredUnitaryCorrectedGroupsR3 CenteredUnitaryCoefficientGroupsR3
open CenteredUnitaryCoefficientTraceR3 CenteredUnitaryTraceHomR2
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryFiltrationR2
open CenteredHermitianFormCorrectionR3 CenteredUnitaryHeisenbergR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (τ : K ≃+* K)

theorem corrected_mem_normal (u : upper F K hquad lengths) :
    correctedFiltration F K hquad lengths τ 1 zero_lt_one u ∈ normal F K hquad lengths ↔
      u ∈ normal F K hquad lengths :=
  corrected_mem_filtration_iff F K hquad lengths τ 2 (by decide) u.val

def correctedNormal : MulAut (normal F K hquad lengths) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _
    (correctedFiltration F K hquad lengths τ 1 (by decide))
    (corrected_mem_normal F K hquad lengths τ)

theorem normalToSecond_corrected (v : normal F K hquad lengths) :
    nextSubgroupEquiv F K hquad lengths 1 zero_lt_one
      (correctedNormal F K hquad lengths τ v) =
        correctedFiltration F K hquad lengths τ 2 (by decide)
          (nextSubgroupEquiv F K hquad lengths 1 (by decide) v) := by
  apply Subtype.ext
  rfl

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (σ : F ≃ₐ[ZMod p] F)
    (hστ : ∀ a : F, τ (algebraMap F K a) = algebraMap F K (σ a))

include hστ in
theorem corrected_trace (u : second F K hquad lengths) :
    traceHom F K hquad lengths (correctedFiltration F K hquad lengths τ 2 (by decide) u) =
      transformedTraceHom F K hquad lengths τ p σ
        (filtrationEquiv F K hquad lengths τ 2 (by decide) u) := by
  apply Multiplicative.toAdd.injective
  apply (algebraMap F K).injective
  rw [algebraMap_traceHom, algebraMap_transformedTraceHom F K hquad lengths τ p σ hστ]
  exact correction_trace F K hquad lengths τ (unitsEquiv K lengths τ u.val)

include hστ in
theorem theta_invariant (u : second F K hquad lengths) :
    CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths
      (correctedFiltration F K hquad lengths τ 2 (by decide) u) =
        CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths u := by
  change FiniteAdditiveCharacterFieldR2.traceLinearCharacter p F
    (traceHom F K hquad lengths (correctedFiltration F K hquad lengths τ 2 (by decide) u)) = _
  rw [corrected_trace F K hquad lengths τ p σ hστ]
  exact theta_equiv F K hquad lengths τ p σ u

include hστ in
theorem normalTheta_invariant (v : normal F K hquad lengths) :
    theta F K hquad lengths p (correctedNormal F K hquad lengths τ v) =
      theta F K hquad lengths p v := by
  change CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths
    (nextSubgroupEquiv F K hquad lengths 1 (by decide)
      (correctedNormal F K hquad lengths τ v)) = _
  rw [normalToSecond_corrected]
  exact theta_invariant F K hquad lengths τ p σ hστ _

include hστ in
/-- Invariance follows from the already constructed actual Heisenberg
character and the proved trace compatibility, not from a supplied eta equation. -/
theorem eta_invariant (u : upper F K hquad lengths) :
    eta F K hquad lengths p (correctedFiltration F K hquad lengths τ 1 (by decide) u) =
      eta F K hquad lengths p u :=
  FiniteHeisenbergIsomorphismR3.compatible_characters_apply
    (normal F K hquad lengths) (normal F K hquad lengths)
    (correctedFiltration F K hquad lengths τ 1 (by decide))
    (corrected_mem_normal F K hquad lengths τ)
    (theta F K hquad lengths p) (theta F K hquad lengths p)
    (normalTheta_invariant F K hquad lengths τ p σ hστ)
    (CenteredUnitaryThetaRadicalR3.theta_invariant F K hquad lengths p)
    (commutator_mem_normal F K hquad lengths) (theta_radical F K hquad lengths p)
    (CenteredUnitaryThetaRadicalR3.theta_invariant F K hquad lengths p)
    (commutator_mem_normal F K hquad lengths) (theta_radical F K hquad lengths p) u

end Feit.CenteredUnitaryCorrectedCharactersR3

namespace Feit.CenteredUnitaryCorrectedPrimeFrobeniusR3
open CenteredUnitaryCorrectedGroupsR3 CenteredUnitaryPrimeFrobeniusR3
open CenteredUnitaryFiltrationR2 CenteredUnitaryThetaRadicalR3

variable (p : ℕ) [Fact p.Prime]
    (F K : Type*) [Field F] [Finite F] [Field K] [Algebra (ZMod p) F] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

def unitaryAutomorphism := correctedUnitary F K hquad lengths (coefficientFrobenius p F K hquad)

def specialUnitaryAutomorphism :=
  correctedSpecialUnitary F K hquad lengths (coefficientFrobenius p F K hquad)

def filtrationAutomorphism (a : ℤ) (ha : 0 < a) :=
  correctedFiltration F K hquad lengths (coefficientFrobenius p F K hquad) a ha

@[simp] theorem filtrationAutomorphism_val (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) :
    (filtrationAutomorphism p F K hquad lengths a ha u).val.val =
      (CenteredHermitianFormCorrectionR3.scaleUnit F K hquad lengths
        (coefficientFrobenius p F K hquad)).val *
          u.val.val.map (fun x => x ^ p) *
            ((CenteredHermitianFormCorrectionR3.scaleUnit F K hquad lengths
              (coefficientFrobenius p F K hquad))⁻¹).val := by
  rw [filtrationAutomorphism, correctedFiltration_val, correctedUnits_val]
  congr 2
  ext i j
  exact coefficientFrobenius_apply p F K hquad _

theorem theta_invariant (u : CenteredUnitaryTraceHomR2.second F K hquad lengths) :
    CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths
      (filtrationAutomorphism p F K hquad lengths 2 (by decide) u) =
        CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths u :=
  CenteredUnitaryCorrectedCharactersR3.theta_invariant F K hquad lengths
    (coefficientFrobenius p F K hquad) p (baseFrobenius p F)
    (frobenius_compatible p F K hquad) u

theorem eta_invariant (u : upper F K hquad lengths) :
    CenteredUnitaryHeisenbergR3.eta F K hquad lengths p
      (filtrationAutomorphism p F K hquad lengths 1 (by decide) u) =
        CenteredUnitaryHeisenbergR3.eta F K hquad lengths p u :=
  CenteredUnitaryCorrectedCharactersR3.eta_invariant F K hquad lengths
    (coefficientFrobenius p F K hquad) p (baseFrobenius p F)
    (frobenius_compatible p F K hquad) u

end Feit.CenteredUnitaryCorrectedPrimeFrobeniusR3
