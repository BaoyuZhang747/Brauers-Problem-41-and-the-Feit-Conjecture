import Feit.CenteredStandardUnitaryPairR3
import Feit.SourceUnitaryStaircaseIsotypicR3

/-! Actual standard-SU coordinates for the same unitary U1 and eta.
Noncentrality is transported through the explicit signed Hermitian isometry;
the p-group theorem then proves the literal pair stabilizer proper. The lower
character is the trace on the original eta-isotypic subspace. Rationality and
actual restriction multiplicity one remain explicit application obligations. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardUnitaryStaircaseIsotypicR3
open CenteredStandardSpecialUnitaryR3 SelectorStabilizerGeometryR2

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

abbrev Ambient := standardSU F K hquad (∑ s, lengths s)
abbrev upper := upperImage F K hquad lengths

local instance ambient_finite : Finite (Ambient F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

theorem upper_not_le_center (hsupport : ∃ s, 2 ≤ lengths s) :
    ¬ upper F K hquad lengths ≤ Subgroup.center (Ambient F K hquad lengths) := by
  obtain ⟨s, hs⟩ := hsupport
  intro hc
  apply CenteredUnitaryNoncentralR3.centered_not_le_center F K hquad lengths
    1 (by decide) (by decide) s hs
  rintro _ ⟨u, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply (standardSpecialUnitaryEquiv F K hquad lengths).injective
  simpa only [map_mul, upperInclusion, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom] using
    Subgroup.mem_center_iff.mp (hc ⟨u, rfl⟩)
      (standardSpecialUnitaryEquiv F K hquad lengths g)

theorem upper_isPGroup (p : ℕ) [CharP F p] :
    IsPGroup p (upper F K hquad lengths) :=
  (CenteredUnitaryFiltrationR2.isPGroup_unitaryFiltration F K hquad lengths p 1
    (by decide)).of_surjective (upperInclusion F K hquad lengths).rangeRestrict
      (upperInclusion F K hquad lengths).rangeRestrict_surjective

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

abbrev eta := upperEta F K hquad lengths p
abbrev lower := originalLower (upper F K hquad lengths) (eta F K hquad lengths p)

theorem eta_field (hsupport : ∃ s, 2 ≤ lengths s) :
    (eta F K hquad lengths p).field = cyclotomicField p := by
  rw [upperEta_field]
  exact CenteredUnitaryDegreeFieldR3.eta_field F K hquad lengths p hsupport

theorem lower_lt_top [Group.IsPerfect (Ambient F K hquad lengths)]
    [IsSimpleGroup (Ambient F K hquad lengths ⧸ Subgroup.center (Ambient F K hquad lengths))]
    (hsupport : ∃ s, 2 ≤ lengths s) : lower F K hquad lengths p < ⊤ := by
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  exact CentralSimplePSubgroupNormalizerR2.pair_stabilizer_lt_top
    (upper F K hquad lengths) (eta F K hquad lengths p) p
    (upper_isPGroup F K hquad lengths p) (upper_not_le_center F K hquad lengths hsupport)

variable (χ : Irr (Ambient F K hquad lengths))
    (hmult : characterInnerProduct (eta F K hquad lengths p : upper F K hquad lengths → ℂ)
      ((χ : Ambient F K hquad lengths → ℂ) ∘ (upper F K hquad lengths).subtype) = 1)

include hmult in
theorem realization_multiplicity :
    characterInnerProduct (eta F K hquad lengths p : upper F K hquad lengths → ℂ)
      (χ.realization.representation.character ∘ (upper F K hquad lengths).subtype) = 1 := by
  have hχ : χ.realization.representation.character =
      (χ : Ambient F K hquad lengths → ℂ) := χ.realization_character
  rwa [hχ]

abbrev betaRepresentation := SourceSelectorCoverR2.betaRepresentation
  χ.realization.representation (upper F K hquad lengths) (eta F K hquad lengths p)

include hmult in
theorem betaRepresentation_irreducible :
    Representation.IsIrreducible (betaRepresentation F K hquad lengths p χ) :=
  SourceSelectorCoverR2.betaRepresentation_irreducible χ.realization.representation
    (upper F K hquad lengths) (eta F K hquad lengths p)
    (realization_multiplicity F K hquad lengths p χ hmult)

def beta : Irr (lower F K hquad lengths p) :=
  SourceSelectorCoverR2.beta χ.realization.representation
    (upper F K hquad lengths) (eta F K hquad lengths p)
    (realization_multiplicity F K hquad lengths p χ hmult)

theorem beta_apply (m : lower F K hquad lengths p) :
    beta F K hquad lengths p χ hmult m =
      (betaRepresentation F K hquad lengths p χ).character m :=
  SourceSelectorCoverR2.beta_apply χ.realization.representation
    (upper F K hquad lengths) (eta F K hquad lengths p)
    (realization_multiplicity F K hquad lengths p χ hmult) m

theorem beta_restriction (u : upper F K hquad lengths) :
    beta F K hquad lengths p χ hmult
      (SourceSelectorCoverR2.stabilizerEquivOriginal (upper F K hquad lengths)
        (eta F K hquad lengths p)
          (IsotypicStabilizerTraceR2.subgroupInclusion (upper F K hquad lengths)
            (eta F K hquad lengths p) u)) = eta F K hquad lengths p u := by
  rw [beta_apply F K hquad lengths p χ hmult]
  change (IsotypicStabilizerTraceR2.representation χ.realization.representation
    (upper F K hquad lengths) (eta F K hquad lengths p)).character
      ((SourceSelectorCoverR2.stabilizerEquivOriginal (upper F K hquad lengths)
        (eta F K hquad lengths p)).symm
          (SourceSelectorCoverR2.stabilizerEquivOriginal (upper F K hquad lengths)
            (eta F K hquad lengths p)
              (IsotypicStabilizerTraceR2.subgroupInclusion (upper F K hquad lengths)
                (eta F K hquad lengths p) u))) = _
  rw [MulEquiv.symm_apply_apply]
  exact IsotypicStabilizerTraceR2.restriction_character χ.realization.representation
    (upper F K hquad lengths) (eta F K hquad lengths p)
    (realization_multiplicity F K hquad lengths p χ hmult) u

theorem beta_field (hsupport : ∃ s, 2 ≤ lengths s) (hrational : χ.field = ⊥) :
    (beta F K hquad lengths p χ hmult).field = cyclotomicField p := by
  have hb := SourceSelectorCoverR2.beta_field_bounds χ.realization.representation
    (upper F K hquad lengths) (eta F K hquad lengths p)
    (realization_multiplicity F K hquad lengths p χ hmult)
  change (eta F K hquad lengths p).field ≤ (beta F K hquad lengths p χ hmult).field ∧
    (beta F K hquad lengths p χ hmult).field ≤
      characterField χ.realization.representation.character ⊔
        (eta F K hquad lengths p).field at hb
  have hχ : χ.realization.representation.character =
      (χ : Ambient F K hquad lengths → ℂ) := χ.realization_character
  rw [hχ] at hb
  change _ ≤ _ ∧ _ ≤ χ.field ⊔ _ at hb
  rw [hrational, bot_sup_eq, eta_field F K hquad lengths p hsupport] at hb
  exact le_antisymm hb.2 hb.1

end Feit.StandardUnitaryStaircaseIsotypicR3
