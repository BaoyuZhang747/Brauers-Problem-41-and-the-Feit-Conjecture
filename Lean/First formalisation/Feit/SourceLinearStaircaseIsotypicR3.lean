import Feit.CenteredLinearEmbeddedPairR3
import Feit.WeightedUnipotentNoncentralR3
import Feit.SourceSelectorSubspaceR2
import Feit.CenteredUnipotentCharacterValuesR2

/-! Conditional isotypic assembly on the literal SL matrix group. The eta
below is the already constructed Heisenberg character on the actual U1
image. For the original ambient irreducible chi, rationality and actual
restriction multiplicity one remain OPEN application obligations, not
published mathematical inputs. Properness and the lower character field
are derived from these explicit premises. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearStaircaseIsotypicR3
open CenteredJordanSumR2 CenteredLinearEmbeddedPairR3
open SelectorStabilizerGeometryR2

variable (K : Type) [Field K] [Finite K]
    {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

abbrev Ambient := Matrix.SpecialLinearGroup (Index lengths) K
abbrev upper := embeddedUpper K lengths
abbrev eta := embeddedEta K lengths p

theorem eta_field (hsupport : ∃ s, 2 ≤ lengths s) :
    (eta K lengths p).field = cyclotomicField p := by
  unfold eta embeddedEta
  rw [EmbeddedHeisenbergInductionR3.imageEta_field]
  exact CenteredUnipotentHeisenbergR2.eta_field K lengths p hsupport

/-- The literal normalizer-character stabilizer inside the original SL. -/
abbrev lower : Subgroup (Ambient K lengths) :=
  originalLower (upper K lengths) (eta K lengths p)

theorem lower_lt_top
    [Group.IsPerfect (Ambient K lengths)]
    [IsSimpleGroup (Ambient K lengths ⧸ Subgroup.center (Ambient K lengths))]
    (hsupport : ∃ s, 2 ≤ lengths s) : lower K lengths p < ⊤ := by
  let : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  obtain ⟨s, hs⟩ := hsupport
  exact WeightedUnipotentNoncentralR3.centered_pair_stabilizer_lt_top p lengths
    1 (by decide) (by decide) s hs (eta K lengths p)

variable (χ : Irr (Ambient K lengths))
    (hmult : characterInnerProduct (eta K lengths p : upper K lengths → ℂ)
      ((χ : Ambient K lengths → ℂ) ∘ (upper K lengths).subtype) = 1)

include hmult in
theorem realization_multiplicity :
    characterInnerProduct (eta K lengths p : upper K lengths → ℂ)
      (χ.realization.representation.character ∘ (upper K lengths).subtype) = 1 := by
  have hχ : χ.realization.representation.character = (χ : Ambient K lengths → ℂ) :=
    χ.realization_character
  rwa [hχ]

abbrev betaRepresentation := SourceSelectorCoverR2.betaRepresentation
  χ.realization.representation (upper K lengths) (eta K lengths p)

include hmult in
theorem betaRepresentation_irreducible :
    Representation.IsIrreducible (betaRepresentation K lengths p χ) :=
  SourceSelectorCoverR2.betaRepresentation_irreducible χ.realization.representation
    (upper K lengths) (eta K lengths p) (realization_multiplicity K lengths p χ hmult)

def beta : Irr (lower K lengths p) :=
  SourceSelectorCoverR2.beta χ.realization.representation (upper K lengths)
    (eta K lengths p) (realization_multiplicity K lengths p χ hmult)

theorem beta_apply (m : lower K lengths p) :
    beta K lengths p χ hmult m = (betaRepresentation K lengths p χ).character m :=
  SourceSelectorCoverR2.beta_apply χ.realization.representation (upper K lengths)
    (eta K lengths p) (realization_multiplicity K lengths p χ hmult) m

/-- Literal restriction recovers the same constructed eta. -/
theorem beta_restriction (u : upper K lengths) :
    beta K lengths p χ hmult
      (SourceSelectorCoverR2.stabilizerEquivOriginal (upper K lengths) (eta K lengths p)
        (IsotypicStabilizerTraceR2.subgroupInclusion (upper K lengths) (eta K lengths p) u)) =
      eta K lengths p u := by
  rw [beta_apply K lengths p χ hmult]
  change (IsotypicStabilizerTraceR2.representation χ.realization.representation
    (upper K lengths) (eta K lengths p)).character
      ((SourceSelectorCoverR2.stabilizerEquivOriginal (upper K lengths) (eta K lengths p)).symm
        (SourceSelectorCoverR2.stabilizerEquivOriginal (upper K lengths) (eta K lengths p)
          (IsotypicStabilizerTraceR2.subgroupInclusion (upper K lengths) (eta K lengths p) u))) = _
  rw [MulEquiv.symm_apply_apply]
  exact IsotypicStabilizerTraceR2.restriction_character χ.realization.representation
    (upper K lengths) (eta K lengths p) (realization_multiplicity K lengths p χ hmult) u

theorem beta_field (hsupport : ∃ s, 2 ≤ lengths s) (hrational : χ.field = ⊥) :
    (beta K lengths p χ hmult).field = cyclotomicField p := by
  have hb := SourceSelectorCoverR2.beta_field_bounds χ.realization.representation
    (upper K lengths) (eta K lengths p) (realization_multiplicity K lengths p χ hmult)
  have hχ : characterField χ.realization.representation.character = χ.field := by
    have hv : χ.realization.representation.character = (χ : Ambient K lengths → ℂ) :=
      χ.realization_character
    rw [hv]
    rfl
  change (eta K lengths p).field ≤ (beta K lengths p χ hmult).field ∧
    (beta K lengths p χ hmult).field ≤
      characterField χ.realization.representation.character ⊔ (eta K lengths p).field at hb
  rw [hχ, hrational, bot_sup_eq, eta_field K lengths p hsupport] at hb
  exact le_antisymm hb.2 hb.1

end Feit.SourceLinearStaircaseIsotypicR3
