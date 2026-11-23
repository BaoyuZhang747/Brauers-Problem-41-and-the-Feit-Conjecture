import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Finite.Defs
import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Interfaces for the finite-simple-group assembly

These are auxiliary interfaces, not a formalisation of CFSG, of the inductive
Feit condition, or of the manuscript's source condition. The group objects are
actual finite nonabelian simple groups. The family-membership predicate and the
two character-theoretic conditions are explicit parameters: connecting them to
concrete families and universal-cover matched pairs remains an open obligation.

In particular, `ManuscriptSourceObligations` is a list of unproved internal
obligations, not a collection of imported literature results. No inhabitant of
that structure or of the classification input is asserted in this file.
-/

universe u

namespace Feit

/-- An actual finite nonabelian simple group, with its operations recorded. -/
structure NonabelianFiniteSimpleGroup where
  Carrier : Type u
  group : Group Carrier
  finite : Finite Carrier
  simple : letI : Group Carrier := group; IsSimpleGroup Carrier
  nonabelian : letI : Group Carrier := group
    ∃ x y : Carrier, x * y ≠ y * x

attribute [instance] NonabelianFiniteSimpleGroup.group
attribute [instance] NonabelianFiniteSimpleGroup.finite
attribute [instance] NonabelianFiniteSimpleGroup.simple

namespace SimpleGroups

/-- The five family branches assigned to published inductive verifications. -/
inductive PublishedFamily
  | alternating
  | sporadic
  | projectiveSpecialLinearTwo
  | suzuki
  | smallRee
  deriving DecidableEq, Repr

/-- The manuscript's remaining family branches; none is proved here. -/
inductive ManuscriptFamily
  | specialLinear
  | specialUnitary
  | symplectic
  | oddOrthogonalOddCharacteristic
  | evenOrthogonalOddCharacteristic
  | evenOrthogonalCharacteristicTwo
  | g2
  | trialityD4
  | largeRee
  | tits
  | f4
  | splitE6
  | twistedE6
  | e7
  | e8
  deriving DecidableEq, Repr

/-- This tag set does not assert that any particular group has a given tag. -/
inductive Family
  | published (family : PublishedFamily)
  | manuscript (family : ManuscriptFamily)
  deriving DecidableEq, Repr

abbrev FamilyMembership := Family → NonabelianFiniteSimpleGroup.{u} → Prop

/-- A supplied classification/recognition result, explicitly separate from the
character-theoretic results. Its membership predicate still requires concrete
family semantics and correct parameter exclusions. -/
structure ClassificationInput (member : FamilyMembership.{u}) : Prop where
  exhaustive : ∀ S, ∃ family, member family S

/-- Source-shaped published inputs. No field follows merely from having the
desired element order in the simple quotient; universal-cover characters and
the full inductive condition must be covered by an eventual implementation. -/
structure PublishedInductiveVerifications
    (member : FamilyMembership.{u})
    (inductiveCondition : NonabelianFiniteSimpleGroup.{u} → Prop) : Prop where
  alternating : ∀ S, member (.published .alternating) S → inductiveCondition S
  sporadic : ∀ S, member (.published .sporadic) S → inductiveCondition S
  projectiveSpecialLinearTwo :
    ∀ S, member (.published .projectiveSpecialLinearTwo) S → inductiveCondition S
  suzuki : ∀ S, member (.published .suzuki) S → inductiveCondition S
  smallRee : ∀ S, member (.published .smallRee) S → inductiveCondition S

/-- Open manuscript obligations. To construct this object for the actual source
condition, the internal family proofs, exceptional covers, low-rank transfers,
and universal-cover/central-quotient interfaces must first be proved. -/
structure ManuscriptSourceObligations
    (member : FamilyMembership.{u})
    (sourceCondition : NonabelianFiniteSimpleGroup.{u} → Prop) : Prop where
  specialLinear : ∀ S, member (.manuscript .specialLinear) S → sourceCondition S
  specialUnitary : ∀ S, member (.manuscript .specialUnitary) S → sourceCondition S
  symplectic : ∀ S, member (.manuscript .symplectic) S → sourceCondition S
  oddOrthogonalOddCharacteristic :
    ∀ S, member (.manuscript .oddOrthogonalOddCharacteristic) S → sourceCondition S
  evenOrthogonalOddCharacteristic :
    ∀ S, member (.manuscript .evenOrthogonalOddCharacteristic) S → sourceCondition S
  evenOrthogonalCharacteristicTwo :
    ∀ S, member (.manuscript .evenOrthogonalCharacteristicTwo) S → sourceCondition S
  g2 : ∀ S, member (.manuscript .g2) S → sourceCondition S
  trialityD4 : ∀ S, member (.manuscript .trialityD4) S → sourceCondition S
  largeRee : ∀ S, member (.manuscript .largeRee) S → sourceCondition S
  tits : ∀ S, member (.manuscript .tits) S → sourceCondition S
  f4 : ∀ S, member (.manuscript .f4) S → sourceCondition S
  splitE6 : ∀ S, member (.manuscript .splitE6) S → sourceCondition S
  twistedE6 : ∀ S, member (.manuscript .twistedE6) S → sourceCondition S
  e7 : ∀ S, member (.manuscript .e7) S → sourceCondition S
  e8 : ∀ S, member (.manuscript .e8) S → sourceCondition S

theorem PublishedInductiveVerifications.for_family
    {member : FamilyMembership.{u}}
    {inductiveCondition : NonabelianFiniteSimpleGroup.{u} → Prop}
    (h : PublishedInductiveVerifications member inductiveCondition)
    (family : PublishedFamily) (S : NonabelianFiniteSimpleGroup.{u})
    (hS : member (.published family) S) : inductiveCondition S := by
  cases family with
  | alternating => exact h.alternating S hS
  | sporadic => exact h.sporadic S hS
  | projectiveSpecialLinearTwo => exact h.projectiveSpecialLinearTwo S hS
  | suzuki => exact h.suzuki S hS
  | smallRee => exact h.smallRee S hS

theorem ManuscriptSourceObligations.for_family
    {member : FamilyMembership.{u}}
    {sourceCondition : NonabelianFiniteSimpleGroup.{u} → Prop}
    (h : ManuscriptSourceObligations member sourceCondition)
    (family : ManuscriptFamily) (S : NonabelianFiniteSimpleGroup.{u})
    (hS : member (.manuscript family) S) : sourceCondition S := by
  cases family with
  | specialLinear => exact h.specialLinear S hS
  | specialUnitary => exact h.specialUnitary S hS
  | symplectic => exact h.symplectic S hS
  | oddOrthogonalOddCharacteristic => exact h.oddOrthogonalOddCharacteristic S hS
  | evenOrthogonalOddCharacteristic => exact h.evenOrthogonalOddCharacteristic S hS
  | evenOrthogonalCharacteristicTwo => exact h.evenOrthogonalCharacteristicTwo S hS
  | g2 => exact h.g2 S hS
  | trialityD4 => exact h.trialityD4 S hS
  | largeRee => exact h.largeRee S hS
  | tits => exact h.tits S hS
  | f4 => exact h.f4 S hS
  | splitE6 => exact h.splitE6 S hS
  | twistedE6 => exact h.twistedE6 S hS
  | e7 => exact h.e7 S hS
  | e8 => exact h.e8 S hS

/-- A nonabelian finite simple group is a section of `G` when it is the
surjective homomorphic image of an actual subgroup of `G`. -/
def IsSimpleSection (G : Type u) [Group G]
    (S : NonabelianFiniteSimpleGroup.{u}) : Prop :=
  ∃ H : Subgroup G, ∃ f : H →* S.Carrier, Function.Surjective f

/-- A section of an actual subgroup is a section of the original group. -/
theorem isSimpleSection_of_subgroup (G : Type u) [Group G]
    (H : Subgroup G) (S : NonabelianFiniteSimpleGroup.{u})
    (hS : IsSimpleSection H S) : IsSimpleSection G S := by
  obtain ⟨K, f, hf⟩ := hS
  let L : Subgroup G := K.map H.subtype
  let e : K ≃* L := K.equivMapOfInjective H.subtype H.subtype_injective
  refine ⟨L, f.comp e.symm.toMonoidHom, ?_⟩
  intro s
  obtain ⟨k, hk⟩ := hf s
  refine ⟨e k, ?_⟩
  change f (e.symm (e k)) = s
  simpa only [e.symm_apply_apply] using hk

/-- A section of a surjective image is a section of the original group. The
subgroup upstairs is the actual preimage subgroup. In particular this applies
to quotient maps, as required by the manuscript's global reduction. -/
theorem isSimpleSection_of_surjective
    {G Q : Type u} [Group G] [Group Q] (f : G →* Q)
    (hf : Function.Surjective f) (S : NonabelianFiniteSimpleGroup.{u})
    (hS : IsSimpleSection Q S) : IsSimpleSection G S := by
  obtain ⟨H, ψ, hψ⟩ := hS
  let φ : H.comap f →* H :=
    { toFun := fun x => ⟨f x, x.property⟩
      map_one' := Subtype.ext f.map_one
      map_mul' := fun x y => Subtype.ext (f.map_mul x y) }
  have hφ : Function.Surjective φ := by
    intro h
    obtain ⟨g, hg⟩ := hf (h : Q)
    refine ⟨⟨g, ?_⟩, ?_⟩
    · change f g ∈ H
      rw [hg]
      exact h.property
    · apply Subtype.ext
      exact hg
  refine ⟨H.comap f, ψ.comp φ, ?_⟩
  intro s
  obtain ⟨h, hh⟩ := hψ s
  obtain ⟨g, hg⟩ := hφ h
  refine ⟨g, ?_⟩
  change ψ (φ g) = s
  rw [hg, hh]

end SimpleGroups
end Feit
