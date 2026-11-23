import Feit.VirtualConvolutionExpansionR11
import Feit.ConvolutionEigenvalueSeparationR11
import Feit.OrthogonalSpectralInterpolationR11

/-! Literal character convolution interpolation. The scalar eigenvalues are
the original character pairings; orthogonality, expansion and separation are
derived from actual irreducible and virtual characters. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.ConvolutionInterpolationR11
open CharacterConvolutionR11 VirtualConvolutionExpansionR11

variable {H J : Type*} [Group H] [Finite H] [Fintype J]

def lambda (c : J → ℂ) (v : J → VirtualCharacter H) (chi : Irr H) : ℂ :=
  ((Nat.card H : ℂ) / chi 1) *
    ∑ j, c j * characterInnerProduct (chi : H → ℂ) (VirtualCharacter.character (v j))

theorem eigenvalue_eq_lambda (c : J → ℂ) (v : J → VirtualCharacter H)
    (chi : Irr H) : eigenvalue c v chi = lambda c v chi := by
  simp only [lambda, Irr.apply_one, eigenvalue_eq_pairing]

/-- These are exactly the source's nonzero integer multiplicity vectors and
failure of rational proportionality, with no eigenvalue-separation premise. -/
theorem lambda_separated (c : J → ℂ) (hc : LinearIndependent ℚ c)
    (v : J → VirtualCharacter H) (E : Finset (Irr H))
    (hm : ∀ chi : E, (fun j => v j chi.val) ≠ 0)
    (hprop : ∀ chi psi : E, chi ≠ psi →
      ¬ ∃ a : ℚ, ∀ j, (v j chi.val : ℚ) = a * (v j psi.val : ℚ)) :
    (∀ chi : E, lambda c v chi.val ≠ 0) ∧
      Function.Injective (fun chi : E => lambda c v chi.val) := by
  have hn : (Nat.card H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hd : ∀ chi : E, (chi.val.degree : ℚ) ≠ 0 :=
    fun chi => Nat.cast_ne_zero.mpr chi.val.degree_pos.ne'
  have hs := ConvolutionEigenvalueSeparationR11.separated c hc
    (fun chi : E => fun j => v j chi.val) hm hprop (Nat.card H : ℚ) hn
    (fun chi : E => (chi.val.degree : ℚ)) hd
  have hs' : (∀ chi : E, eigenvalue c v chi.val ≠ 0) ∧
      Function.Injective (fun chi : E => eigenvalue c v chi.val) := by
    simpa only [ConvolutionEigenvalueSeparationR11.weightedValue_complex,
      Rat.cast_natCast, eigenvalue] using hs
  simpa only [eigenvalue_eq_lambda] using hs'

/-- X/lambda_chi times the product over the other members of E. -/
def interpolant (c : J → ℂ) (v : J → VirtualCharacter H)
    (E : Finset (Irr H)) (chi : E) : Polynomial ℂ :=
  ZeroConstantInterpolationR11.selector (fun psi : E => lambda c v psi.val) chi

theorem interpolant_formula (c : J → ℂ) (v : J → VirtualCharacter H)
    (E : Finset (Irr H)) (chi : E) :
    interpolant c v E chi =
      (Polynomial.C (lambda c v chi.val)⁻¹ * Polynomial.X) *
        ∏ psi ∈ Finset.univ.erase chi,
          ((Polynomial.X - Polynomial.C (lambda c v psi.val)) *
            Polynomial.C (lambda c v chi.val - lambda c v psi.val)⁻¹) := rfl

theorem interpolant_constant_zero (c : J → ℂ) (v : J → VirtualCharacter H)
    (E : Finset (Irr H)) (chi : E) : (interpolant c v E chi).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact ZeroConstantInterpolationR11.selector_eval_zero _ _

/-- The selected polynomial recovers the actual character in the convolution
algebra, even when E does not contain all irreducible characters. -/
theorem character_interpolation (c : J → ℂ) (hc : LinearIndependent ℚ c)
    (v : J → VirtualCharacter H) (E : Finset (Irr H))
    (hv : ∀ j, (v j).support ⊆ E)
    (hm : ∀ chi : E, (fun j => v j chi.val) ≠ 0)
    (hprop : ∀ chi psi : E, chi ≠ psi →
      ¬ ∃ a : ℚ, ∀ j, (v j chi.val : ℚ) = a * (v j psi.val : ℚ))
    (chi : E) :
    ofFunction (chi.val : H → ℂ) = ((Nat.card H : ℂ) / chi.val 1) •
      Polynomial.aeval (ofFunction (linearCombination c v)) (interpolant c v E chi) := by
  obtain ⟨hne, hinj⟩ := lambda_separated c hc v E hm hprop
  have he : ∀ a b : E, idempotent a.val * idempotent b.val =
      if a = b then idempotent a.val else 0 := by
    intro a b
    simpa only [Subtype.val_inj] using idempotent_mul a.val b.val
  have hx : OrthogonalPolynomialEvaluationR11.spectralSum
      (fun a : E => lambda c v a.val) (fun a : E => idempotent a.val) =
        ofFunction (linearCombination c v) := by
    simpa only [OrthogonalPolynomialEvaluationR11.spectralSum, eigenvalue_eq_lambda]
      using (expansion c v E hv).symm
  have hs := OrthogonalSpectralInterpolationR11.selector_aeval
    (fun a : E => lambda c v a.val) (fun a : E => idempotent a.val)
    he hinj hne chi
  rw [hx] at hs
  change Polynomial.aeval (ofFunction (linearCombination c v))
    (interpolant c v E chi) = idempotent chi.val at hs
  rw [hs, Irr.apply_one]
  exact character_from_idempotent chi.val

/-- Pointwise literal formula, with every displayed scalar denominator
nonzero. Polynomial evaluation uses the actual left-convolution product. -/
theorem convolution_interpolation (c : J → ℂ) (hc : LinearIndependent ℚ c)
    (v : J → VirtualCharacter H) (E : Finset (Irr H))
    (hv : ∀ j, (v j).support ⊆ E)
    (hm : ∀ chi : E, (fun j => v j chi.val) ≠ 0)
    (hprop : ∀ chi psi : E, chi ≠ psi →
      ¬ ∃ a : ℚ, ∀ j, (v j chi.val : ℚ) = a * (v j psi.val : ℚ)) :
    (∀ chi : E, lambda c v chi.val ≠ 0) ∧
    (∀ chi psi : E, chi ≠ psi → lambda c v chi.val - lambda c v psi.val ≠ 0) ∧
    ∀ (chi : E) (x : H), chi.val x = ((Nat.card H : ℂ) / chi.val 1) *
      (Polynomial.aeval (ofFunction (linearCombination c v))
        (interpolant c v E chi)).coeff x := by
  obtain ⟨hne, hinj⟩ := lambda_separated c hc v E hm hprop
  refine ⟨hne, ?_, ?_⟩
  · intro chi psi hne'
    exact sub_ne_zero.mpr (fun h => hne' (hinj h))
  · intro chi x
    have h := congrArg (fun a : MonoidAlgebra ℂ H => a.coeff x)
      (character_interpolation c hc v E hv hm hprop chi)
    simpa only [ofFunction_coeff, MonoidAlgebra.coeff_smul_apply, smul_eq_mul] using h

end Feit.ConvolutionInterpolationR11
