import Feit.CenteredUnitarySemilinearPairsR3
import Feit.FiniteFieldAutomorphismRestrictionR3

/-! A source-shaped semilinear supplement with no base-automorphism or
character-compatibility premise. Every actual coefficient automorphism is
restricted to the embedded finite field by the proved roots criterion.
Full abstract automorphism generation remains a separate standard theorem. -/

noncomputable section
namespace Feit.CenteredUnitarySemilinearSupplementR3
open CenteredUnitarySemilinearPairsR3 CenteredUnitaryScalarGroupsR3
open CenteredUnitaryScalarCentralizerR3 CenteredUnitaryFiltrationR2
open CenteredUnitaryCayleyR2 CenteredUnitaryTransvectionsR3
open CenteredUnitaryCoefficientGroupsR3 CenteredHermitianFormCorrectionR3
open CenteredStringHermitianR2 QuadraticFiniteFieldTraceOneR2
open CenteredUnitaryTraceHomR2 CenteredUnitaryThetaRadicalR3 CenteredUnitaryHeisenbergR3
open FiniteFieldAutomorphismRestrictionR3 CenteredUnitaryCorrectedGroupsR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (τ : K ≃+* K) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem corrected_theta_invariant (u : second F K hquad lengths) :
    CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths
      (correctedFiltration F K hquad lengths τ 2 (by decide) u) =
        CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths u :=
  CenteredUnitaryCorrectedCharactersR3.theta_invariant F K hquad lengths τ p
    (baseAlgEquiv F K τ p) (compatible F K τ p) u

theorem corrected_eta_invariant (u : upper F K hquad lengths) :
    eta F K hquad lengths p (correctedFiltration F K hquad lengths τ 1 zero_lt_one u) =
      eta F K hquad lengths p u :=
  CenteredUnitaryCorrectedCharactersR3.eta_invariant F K hquad lengths τ p
    (baseAlgEquiv F K τ p) (compatible F K τ p) u

variable (hp : ∀ s, 0 < lengths s)

/-- The Gram equation is the definition of the actual semilinear isometry.
Everything in the supplement conclusion, including the character equations,
is constructed from it and the literal length-one block. -/
theorem exists_semilinear_pair_factor (s₀ : S) (h₀ : lengths s₀ = 1)
    (g : (SourceMatrix K lengths)ˣ)
    (hg : (g.val.map (sigma F K hquad)).transpose * hermitianForm F K hquad lengths *
      g.val = transformedForm F K hquad lengths τ) :
    ∃ n : specialUnitarySubgroup F K hquad lengths,
      ∃ c : S → normOneUnits F K hquad,
        g = n.val * normOneScalarHom F K hquad lengths c * scaleUnit F K hquad lengths τ ∧
        (∀ u : (SourceMatrix K lengths)ˣ,
          g * unitsEquiv K lengths τ u * g⁻¹ =
            n.val * residualUnits F K hquad lengths τ c u * n.val⁻¹) ∧
        (∀ a (ha : 0 < a) (u : (SourceMatrix K lengths)ˣ),
          residualUnits F K hquad lengths τ c u ∈ unitaryFiltration F K hquad lengths a ha ↔
            u ∈ unitaryFiltration F K hquad lengths a ha) ∧
        (∀ u : second F K hquad lengths,
          CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths
            (residualFiltration F K hquad lengths τ hp c 2 (by decide) u) =
              CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths u) ∧
        (∀ u : upper F K hquad lengths,
          eta F K hquad lengths p (residualFiltration F K hquad lengths τ hp c 1 zero_lt_one u) =
            eta F K hquad lengths p u) :=
  CenteredUnitarySemilinearPairsR3.exists_semilinear_pair_factor F K hquad lengths τ hp p
    (baseAlgEquiv F K τ p) (compatible F K τ p) s₀ h₀ g hg

/-- The residual action is an actual automorphism of the determinant-one
unitary group, and its displayed inner factor acts there literally. -/
theorem exists_special_automorphism_factor (s₀ : S) (h₀ : lengths s₀ = 1)
    (g : (SourceMatrix K lengths)ˣ)
    (hg : (g.val.map (sigma F K hquad)).transpose * hermitianForm F K hquad lengths *
      g.val = transformedForm F K hquad lengths τ) :
    ∃ n : specialUnitarySubgroup F K hquad lengths,
      ∃ c : S → normOneUnits F K hquad,
        ∀ u : specialUnitarySubgroup F K hquad lengths,
          g * unitsEquiv K lengths τ u.val * g⁻¹ =
            (n * residualSpecialUnitary F K hquad lengths τ hp c u * n⁻¹).val := by
  obtain ⟨n, c, hc⟩ := exists_semilinear_scalar_factor F K hquad lengths τ hp s₀ h₀ g hg
  refine ⟨n, c, ?_⟩
  intro u
  rw [hc]
  change _ = n.val * (normOneScalarHom F K hquad lengths c *
    (scaleUnit F K hquad lengths τ * unitsEquiv K lengths τ u.val *
      (scaleUnit F K hquad lengths τ)⁻¹) * (normOneScalarHom F K hquad lengths c)⁻¹) * n.val⁻¹
  group

end Feit.CenteredUnitarySemilinearSupplementR3

