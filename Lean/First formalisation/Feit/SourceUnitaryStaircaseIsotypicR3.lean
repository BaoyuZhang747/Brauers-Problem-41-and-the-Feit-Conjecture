import Feit.UnipotentCharacterCoordinatesR3
import Feit.SourceUnitaryStaircaseHeisenbergR3
import Feit.SourceSelectorSubspaceR2

/-!
The actual lower isotypic character in the final unipotent-staircase paragraph.
The constructed eta is transported into the literal signed special-unitary
group, and the lower subgroup is its actual normalizer-character stabilizer.
Ambient-character rationality and actual restriction multiplicity one remain
explicit: their type-A/GGGR application is not proved here. The lower field,
support and properness are derived rather than supplied as premises.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryStaircaseIsotypicR3

open CenteredUnitaryTransvectionsR3 CenteredUnitaryNoncentralR3
open UnipotentCharacterCoordinatesR3 SelectorStabilizerGeometryR2

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

abbrev Ambient := specialUnitarySubgroup F K hquad lengths

local instance ambient_finite : Finite (Ambient F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

abbrev upper : Subgroup (Ambient F K hquad lengths) :=
  specialUnitaryFiltration F K hquad lengths 1 (by decide)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

/-- The same constructed Heisenberg character, in its actual SU subgroup. -/
def eta : Irr (upper F K hquad lengths) :=
  specialUnitaryCharacter F K hquad lengths 1 (by decide)
    (CenteredUnitaryHeisenbergR3.eta F K hquad lengths p)

@[simp] theorem eta_original (u : CenteredUnitaryThetaRadicalR3.upper F K hquad lengths) :
    eta F K hquad lengths p (specialUnitaryEquiv F K hquad lengths 1 (by decide) u) =
      CenteredUnitaryHeisenbergR3.eta F K hquad lengths p u :=
  specialUnitaryCharacter_equiv F K hquad lengths 1 (by decide) _ u

theorem eta_field (hsupport : ∃ s, 2 ≤ lengths s) :
    (eta F K hquad lengths p).field = cyclotomicField p := by
  rw [eta, specialUnitaryCharacter_field]
  exact CenteredUnitaryDegreeFieldR3.eta_field F K hquad lengths p hsupport

/-- The literal pair stabilizer as a subgroup of the original SU group. -/
def lower : Subgroup (Ambient F K hquad lengths) :=
  originalLower (upper F K hquad lengths) (eta F K hquad lengths p)

theorem lower_lt_top
    [Group.IsPerfect (Ambient F K hquad lengths)]
    [IsSimpleGroup (Ambient F K hquad lengths ⧸ Subgroup.center (Ambient F K hquad lengths))]
    (hsupport : ∃ s, 2 ≤ lengths s) : lower F K hquad lengths p < ⊤ := by
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  obtain ⟨s, hs⟩ := hsupport
  exact centered_pair_stabilizer_lt_top F K hquad lengths p 1 (by decide) (by decide)
    s hs (eta F K hquad lengths p)

variable (χ : Irr (Ambient F K hquad lengths))
  (hmult : characterInnerProduct (eta F K hquad lengths p : upper F K hquad lengths → ℂ)
    ((χ : Ambient F K hquad lengths → ℂ) ∘ (upper F K hquad lengths).subtype) = 1)

include hmult in
theorem realization_multiplicity :
    characterInnerProduct (eta F K hquad lengths p : upper F K hquad lengths → ℂ)
      (χ.realization.representation.character ∘ (upper F K hquad lengths).subtype) = 1 := by
  have hχ : χ.realization.representation.character = (χ : Ambient F K hquad lengths → ℂ) :=
    χ.realization_character
  rwa [hχ]

/-- Actual isotypic representation, with coordinates on the original subgroup M. -/
def betaRepresentation :=
  SourceSelectorCoverR2.betaRepresentation χ.realization.representation
    (upper F K hquad lengths) (eta F K hquad lengths p)

include hmult in
theorem betaRepresentation_irreducible :
    Representation.IsIrreducible (betaRepresentation F K hquad lengths p χ) :=
  SourceSelectorCoverR2.betaRepresentation_irreducible χ.realization.representation
    (upper F K hquad lengths) (eta F K hquad lengths p)
    (realization_multiplicity F K hquad lengths p χ hmult)

/-- The actual irreducible trace of the selected isotypic action. -/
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

/-- Restriction to the original U1 recovers the same eta, not only its field. -/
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
  have hχ : characterField χ.realization.representation.character = χ.field := by
    have hv : χ.realization.representation.character = (χ : Ambient F K hquad lengths → ℂ) :=
      χ.realization_character
    rw [hv]
    rfl
  change (eta F K hquad lengths p).field ≤ (beta F K hquad lengths p χ hmult).field ∧
    (beta F K hquad lengths p χ hmult).field ≤
      characterField χ.realization.representation.character ⊔ (eta F K hquad lengths p).field at hb
  rw [hχ, hrational, bot_sup_eq, eta_field F K hquad lengths p hsupport] at hb
  exact le_antisymm hb.2 hb.1

/-- The source descending lengths discharge support. Rationality and actual
multiplicity one are the only character premises; properness is a conclusion. -/
theorem unipotent_lower_field (a : ℕ) (ha : 2 ≤ a)
    [Group.IsPerfect (Ambient F K hquad (UniformStaircaseLengthsR2.lengths 1 a))]
    [IsSimpleGroup (Ambient F K hquad (UniformStaircaseLengthsR2.lengths 1 a) ⧸
      Subgroup.center (Ambient F K hquad (UniformStaircaseLengthsR2.lengths 1 a)))]
    (χ : Irr (Ambient F K hquad (UniformStaircaseLengthsR2.lengths 1 a)))
    (hmult : characterInnerProduct
      (eta F K hquad (UniformStaircaseLengthsR2.lengths 1 a) p :
        upper F K hquad (UniformStaircaseLengthsR2.lengths 1 a) → ℂ)
      ((χ : Ambient F K hquad (UniformStaircaseLengthsR2.lengths 1 a) → ℂ) ∘
        (upper F K hquad (UniformStaircaseLengthsR2.lengths 1 a)).subtype) = 1)
    (hrational : χ.field = ⊥) :
    lower F K hquad (UniformStaircaseLengthsR2.lengths 1 a) p < ⊤ ∧
      (beta F K hquad (UniformStaircaseLengthsR2.lengths 1 a) p χ hmult).field = cyclotomicField p := by
  have hs := UnitaryStaircaseParametersR3.unipotent_contains_nontrivial a ha
  exact ⟨lower_lt_top F K hquad _ p hs, beta_field F K hquad _ p χ hmult hs hrational⟩

end Feit.SourceUnitaryStaircaseIsotypicR3
