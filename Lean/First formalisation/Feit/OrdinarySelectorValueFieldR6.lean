import Feit.OrdinarySelectorMatchedTransportR6
import Feit.PrimitivePowerValueFieldR3

/-! The precise remaining cyclotomic step for a selected actual beta.
A literal beta value, equal to a nonzero rational multiple of a primitive
root power, yields its missing cyclotomic lower bound. Together with the
already-shaped constituent upper bound and the proved projector field bounds,
this determines the beta field and derives the selector field inclusion.
The actual value formula is an explicit OPEN mathematical premise here,
not a literature input. No scalar value, total multiplicity-one assertion,
full supplement or general-a manuscript theorem is proved by this packet. -/

noncomputable section
namespace Feit.OrdinarySelectorValueFieldR6
open SelectorStabilizerGeometryR2 SourceSelectorCoverR2 SelectorAutomorphismGeometryR2

local instance {N : Type} [Group N] (chi : Irr N) :
    Nonempty (Fin chi.realization.dimension) := ⟨⟨0, chi.realization.degree_pos⟩⟩
local instance {N : Type} [Group N] (chi : Irr N) :
    Representation.IsIrreducible chi.realization.representation := chi.realization.irreducible

variable {N : Type} [Group N] [Finite N] (theta : Irr N) (U : Subgroup N) (eta0 : Irr U)
  (hs : characterInnerProduct (eta0 : U → ℂ)
    (theta.realization.representation.character ∘ U.subtype) = 1)
  (d : ℕ) (hd : 0 < d) (z : ℂ) (hz : IsPrimitiveRoot z d) (b : ℤ)
  (c : ℚ) (hc : c ≠ 0) (m : originalLower U eta0)
  (hvalue : beta theta.realization.representation U eta0 hs m = (c : ℂ) * z ^ b)
  (hupper : theta.field ≤ cyclotomicField (d / Nat.gcd d b.natAbs) ⊔ eta0.field)

include hd hz hc hvalue hupper in
theorem beta_field_eq_of_value :
    (beta theta.realization.representation U eta0 hs).field =
      cyclotomicField (d / Nat.gcd d b.natAbs) ⊔ eta0.field := by
  have hlower : cyclotomicField (d / Nat.gcd d b.natAbs) ≤
      (beta theta.realization.representation U eta0 hs).field :=
    PrimitivePowerValueFieldR3.cyclotomic_le_characterField_of_value
      (beta theta.realization.representation U eta0 hs : originalLower U eta0 → ℂ)
      m hd hz b hc hvalue
  have hb := beta_field_bounds theta.realization.representation U eta0 hs
  have hchar : characterField theta.realization.representation.character = theta.field :=
    congrArg characterField theta.realization_character
  rw [hchar] at hb
  exact le_antisymm (hb.2.trans (sup_le hupper le_sup_right)) (sup_le hlower hb.1)

include hd hz hc hvalue hupper in
theorem field_inclusion_of_value :
    theta.field ≤ (beta theta.realization.representation U eta0 hs).field := by
  rw [beta_field_eq_of_value theta U eta0 hs d hd z hz b c hc m hvalue hupper]
  exact hupper

variable [Group.IsPerfect N]
  (hproduct : InnerProduct (automorphisms theta) (lowerAutomorphisms theta U eta0))
  (hproper : originalLower U eta0 < ⊤)
  (hOmega : BrauerRealisationInput (OrdinarySelectorMatchedTransportR6.cover theta))
  (hLower : BrauerRealisationInput (OrdinarySelectorMatchedTransportR6.coverLower theta U eta0))

include hd hz hc hvalue hupper hproduct hproper hOmega hLower in
/-- The actual source selector with its field premise derived from one literal
beta value; all original lower-group and beta identities are retained. -/
theorem source_selector_of_value :
    (beta theta.realization.representation U eta0 hs).field =
      cyclotomicField (d / Nat.gcd d b.natAbs) ⊔ eta0.field ∧
    Representation.IsIrreducible (betaRepresentation theta.realization.representation U eta0) ∧
      ∃ P : CyclotomicMatchedPairRealization N theta.realization (automorphisms theta),
        ∃ f : originalLower U eta0 ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ x, P.normalEquiv ⟨(f x).val, (f x).property.1⟩ = x.val) ∧
          (∀ x, P.pair.alpha.character (f x) =
            beta theta.realization.representation U eta0 hs x) := by
  refine ⟨beta_field_eq_of_value theta U eta0 hs d hd z hz b c hc m hvalue hupper, ?_⟩
  exact SourceSelectorCoverR2.source_selector theta theta.realization.representation
    (fun n => congrFun theta.realization_character n) U eta0 hs hproduct hproper
    (field_inclusion_of_value theta U eta0 hs d hd z hz b c hc m hvalue hupper)
    hOmega hLower

end Feit.OrdinarySelectorValueFieldR6
