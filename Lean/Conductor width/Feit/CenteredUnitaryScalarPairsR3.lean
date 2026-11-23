import Feit.CenteredUnitaryScalarGroupsR3
import Feit.CenteredUnitaryCorrectedCharactersR3

/-! Literal norm-one block scalar conjugation preserves the constructed
trace character and Heisenberg character on the actual unitary filtration.
Consequently every GU conjugation factors into inner SU conjugation and
one explicitly proved pair-preserving automorphism when a length-one block
is present. No pair-stabilizer or automorphism-classification premise occurs. -/

noncomputable section
namespace Feit.CenteredUnitaryScalarPairsR3
open CenteredUnitaryScalarGroupsR3 CenteredUnitaryScalarCentralizerR3
open CenteredUnitaryFiltrationR2 CenteredUnitaryThetaRadicalR3
open CenteredUnitaryTraceHomR2 CenteredUnitaryHeisenbergR3
open CenteredUnitaryCayleyR2 CenteredUnitaryTransvectionsR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (c : S → normOneUnits F K hquad) (hp : ∀ s, 0 < lengths s)

theorem scalar_mem_normal (u : upper F K hquad lengths) :
    scalarFiltration F K hquad lengths c hp 1 zero_lt_one u ∈ normal F K hquad lengths ↔
      u ∈ normal F K hquad lengths :=
  scalar_mem_filtration_iff F K hquad lengths c hp 2 (by decide) u.val

def scalarNormal : MulAut (normal F K hquad lengths) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _
    (scalarFiltration F K hquad lengths c hp 1 zero_lt_one)
    (scalar_mem_normal F K hquad lengths c hp)

theorem normalToSecond_scalar (v : normal F K hquad lengths) :
    nextSubgroupEquiv F K hquad lengths 1 zero_lt_one
      (scalarNormal F K hquad lengths c hp v) =
        scalarFiltration F K hquad lengths c hp 2 (by decide)
          (nextSubgroupEquiv F K hquad lengths 1 zero_lt_one v) := by
  apply Subtype.ext
  rfl

theorem scalar_trace (u : second F K hquad lengths) :
    traceHom F K hquad lengths (scalarFiltration F K hquad lengths c hp 2 (by decide) u) =
      traceHom F K hquad lengths u := by
  apply Multiplicative.toAdd.injective
  apply (algebraMap F K).injective
  rw [algebraMap_traceHom, algebraMap_traceHom]
  exact scalarConjugation_trace F K hquad lengths c u.val

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem theta_invariant (u : second F K hquad lengths) :
    CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths
      (scalarFiltration F K hquad lengths c hp 2 (by decide) u) =
        CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths u := by
  change FiniteAdditiveCharacterFieldR2.traceLinearCharacter p F
    (traceHom F K hquad lengths (scalarFiltration F K hquad lengths c hp 2 (by decide) u)) = _
  rw [scalar_trace]
  rfl

theorem normalTheta_invariant (v : normal F K hquad lengths) :
    theta F K hquad lengths p (scalarNormal F K hquad lengths c hp v) =
      theta F K hquad lengths p v := by
  change CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths
    (nextSubgroupEquiv F K hquad lengths 1 zero_lt_one
      (scalarNormal F K hquad lengths c hp v)) = _
  rw [normalToSecond_scalar]
  exact theta_invariant F K hquad lengths c hp p _

theorem eta_invariant (u : upper F K hquad lengths) :
    eta F K hquad lengths p (scalarFiltration F K hquad lengths c hp 1 zero_lt_one u) =
      eta F K hquad lengths p u :=
  FiniteHeisenbergIsomorphismR3.compatible_characters_apply
    (normal F K hquad lengths) (normal F K hquad lengths)
    (scalarFiltration F K hquad lengths c hp 1 zero_lt_one)
    (scalar_mem_normal F K hquad lengths c hp)
    (theta F K hquad lengths p) (theta F K hquad lengths p)
    (normalTheta_invariant F K hquad lengths c hp p)
    (CenteredUnitaryThetaRadicalR3.theta_invariant F K hquad lengths p)
    (commutator_mem_normal F K hquad lengths) (theta_radical F K hquad lengths p)
    (CenteredUnitaryThetaRadicalR3.theta_invariant F K hquad lengths p)
    (commutator_mem_normal F K hquad lengths) (theta_radical F K hquad lengths p) u

/-- The actual GU action on SU is an inner SU action followed by a literal
block-scalar action preserving every U_a and the same constructed eta. -/
theorem exists_special_scalar_pair_factor (s₀ : S) (h₀ : lengths s₀ = 1)
    (g : unitarySubgroup F K hquad lengths) :
    ∃ n : specialUnitarySubgroup F K hquad lengths,
      ∃ c : S → normOneUnits F K hquad,
        g.val = n.val * normOneScalarHom F K hquad lengths c ∧
        (∀ u : (SourceMatrix K lengths)ˣ,
          g.val * u * g.val⁻¹ = n.val * scalarConjugation F K hquad lengths c u * n.val⁻¹) ∧
        (∀ a (ha : 0 < a) (u : (SourceMatrix K lengths)ˣ),
          scalarConjugation F K hquad lengths c u ∈ unitaryFiltration F K hquad lengths a ha ↔
            u ∈ unitaryFiltration F K hquad lengths a ha) ∧
        (∀ u : second F K hquad lengths,
          CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths
            (scalarFiltration F K hquad lengths c hp 2 (by decide) u) =
              CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths u) ∧
        (∀ u : upper F K hquad lengths,
          eta F K hquad lengths p (scalarFiltration F K hquad lengths c hp 1 zero_lt_one u) =
            eta F K hquad lengths p u) := by
  obtain ⟨n, c, hc⟩ := exists_special_scalar_factor F K hquad lengths hp s₀ h₀ g
  refine ⟨n, c, hc, ?_, scalar_mem_filtration_iff F K hquad lengths c hp,
    theta_invariant F K hquad lengths c hp p, eta_invariant F K hquad lengths c hp p⟩
  intro u
  rw [hc]
  change _ = n.val * (normOneScalarHom F K hquad lengths c * u *
    (normOneScalarHom F K hquad lengths c)⁻¹) * n.val⁻¹
  group

end Feit.CenteredUnitaryScalarPairsR3

