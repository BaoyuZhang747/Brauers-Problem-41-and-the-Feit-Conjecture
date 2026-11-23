import Feit.BKNTKnownFamilies
import Feit.SimpleConditionTransport
import Feit.BKNTOriginalSourceConclusionR51

/-! Original five-family application, at the precise published-input boundary.

Alternating and PSL2 membership uses the retained constructed Mathlib models.
The other three families use actual finite simple-group carriers supplied by
the explicit published model dictionary: the named sporadic simple groups,
Sz(2^(2*f+1)) and 2G2(3^(2*f+1)), with f >= 1. No dictionary inhabitant is
constructed here. Its identification with those published groups is an exact
external model input, separately recorded in the source contract. The names
alone do not assert the existence or identification of any group.

Every application requires an actual group isomorphism to the SAME selected
carrier on which the published strong inductive certificate is assumed.
The finite universal cover and its full certificate are retained under that
isomorphism by SimpleConditionTransport. In particular the exceptional covers
of A6, A7, PSL2(9), and Sz(8) are not replaced by their simple quotients.
No source condition, weaker character-intravariant condition, or unproved
Definition-3.1-to-source implication is supplied as a background premise.
-/

noncomputable section
namespace Feit.BKNTKnownOriginalModelsR51

universe u

/-- The twenty-six named sporadic simple groups; this type supplies names only. -/
inductive SporadicName
  | m11 | m12 | m22 | m23 | m24
  | j1 | j2 | j3 | j4
  | co1 | co2 | co3
  | fi22 | fi23 | fi24prime
  | hs | mcl | he | ru | suz | onan | hn | ly | th | babyMonster | monster

/-- The exact positive parameter range in the original Suzuki and Ree clause. -/
abbrev PositiveParameter := {f : ℕ // 1 ≤ f}

/-- Actual selected finite-group models from the published model input.
This is data, not an assertion that arbitrary names identify particular groups. -/
structure PublishedExceptionalModels where
  sporadic : SporadicName → NonabelianFiniteSimpleGroup.{u}
  suzuki : PositiveParameter → NonabelianFiniteSimpleGroup.{u}
  ree : PositiveParameter → NonabelianFiniteSimpleGroup.{u}

/-- Literal isomorphism to one of the selected named sporadic carriers. -/
def IsSporadicModel (D : PublishedExceptionalModels.{u})
    (S : NonabelianFiniteSimpleGroup.{u}) : Prop :=
  ∃ name, Nonempty (S.Carrier ≃* (D.sporadic name).Carrier)

/-- Literal isomorphism to the selected Sz(2^(2*f+1)) carrier, f >= 1. -/
def IsSuzukiModel (D : PublishedExceptionalModels.{u})
    (S : NonabelianFiniteSimpleGroup.{u}) : Prop :=
  ∃ f, Nonempty (S.Carrier ≃* (D.suzuki f).Carrier)

/-- Literal isomorphism to the selected 2G2(3^(2*f+1)) carrier, f >= 1. -/
def IsReeModel (D : PublishedExceptionalModels.{u})
    (S : NonabelianFiniteSimpleGroup.{u}) : Prop :=
  ∃ f, Nonempty (S.Carrier ≃* (D.ree f).Carrier)

/-- The original five alternatives, all on actual group carriers. -/
def IsKnownModel (D : PublishedExceptionalModels.{u})
    (S : NonabelianFiniteSimpleGroup.{u}) : Prop :=
  BKNT.IsAlternatingModel S ∨ BKNT.IsProjectiveLinearTwoModel S ∨
    IsSporadicModel D S ∨ IsSuzukiModel D S ∨ IsReeModel D S

/-- Precisely the five established strong inductive inputs: BKNT Theorems
5.1, 7.17 and 8.6, and Tapp Theorems A and B. These statements use the SAME
selected carriers, including their actual finite universal covers. -/
structure PublishedStrongInputs (D : PublishedExceptionalModels.{u}) : Prop where
  alternating : BKNT.AlternatingInductiveInput.{u}
  projectiveLinearTwo : BKNT.ProjectiveLinearTwoInductiveInput.{u}
  sporadic : ∀ name, BKNT.HasInductiveFeitCertificate (D.sporadic name)
  suzuki : ∀ f, BKNT.HasInductiveFeitCertificate (D.suzuki f)
  ree : ∀ f, BKNT.HasInductiveFeitCertificate (D.ree f)

/-- The exact original known-family conclusion from the precise five cited
inputs and actual carrier membership. No source-condition premise is used. -/
theorem original_known_families_inductive
    (D : PublishedExceptionalModels.{u}) (published : PublishedStrongInputs D)
    (S : NonabelianFiniteSimpleGroup.{u}) (hS : IsKnownModel D S) :
    BKNT.HasInductiveFeitCertificate S := by
  rcases hS with hAlt | hLinear | hSporadic | hSuzuki | hRee
  · exact published.alternating S hAlt
  · exact published.projectiveLinearTwo S hLinear
  · obtain ⟨name, ⟨e⟩⟩ := hSporadic
    exact BKNT.hasInductiveFeitCertificate_of_equiv e.symm (published.sporadic name)
  · obtain ⟨f, ⟨e⟩⟩ := hSuzuki
    exact BKNT.hasInductiveFeitCertificate_of_equiv e.symm (published.suzuki f)
  · obtain ⟨f, ⟨e⟩⟩ := hRee
    exact BKNT.hasInductiveFeitCertificate_of_equiv e.symm (published.ree f)

/-- The original application to the manuscript's source condition uses the
now-proved same-certificate conversion, with no obsolete extra implication. -/
theorem original_known_families_have_source
    (D : PublishedExceptionalModels.{u}) (published : PublishedStrongInputs D)
    (S : NonabelianFiniteSimpleGroup.{u}) (hS : IsKnownModel D S) :
    HasCyclotomicSource S :=
  BKNTOriginalSourceConclusionR51.has_source_of_inductive_certificate S
    (original_known_families_inductive D published S hS)

end Feit.BKNTKnownOriginalModelsR51

run_cmd do
  for name in [``Feit.BKNTKnownOriginalModelsR51.original_known_families_inductive,
      ``Feit.BKNTKnownOriginalModelsR51.original_known_families_have_source] do
    match ← Lean.getConstInfo name with
    | .thmInfo _ => Lean.logInfo m!"FEIT_EXPORT {name}"
    | _ => throwError "Not a theorem"
