import Feit.ConductorWidthInvolutionRestriction
import Feit.ConductorWidthUnitaryKappaOuter
import Feit.ConductorWidthUnitaryKappaIrred
import Feit.ConductorWidthUnitaryOuterInl

/-! The actual extension on the literal SU3 graph semidirect product.
Every producer uses the same quadratic central projector space and the
prescribed restricted symplectic operator. No character or extension input
is supplied to the final definitions. -/

noncomputable section
namespace Feit.ConductorWidthUnitary
open Representation ConductorWidthWeil

variable (q : ℕ) [Fact q.Prime]

theorem etaCovariance (hq : Admissible q) (s : SU3 q) :
    kappaOperator q hq * kappaRepresentation q hq s =
      kappaRepresentation q hq
        (graphAction q ConductorWidthInvolutionExtension.generator s) * kappaOperator q hq := by
  simpa only [ConductorWidthInvolutionExtension.generator, graphAction_one] using
    kappaOperator_graph q hq s

def etaRepresentation (hq : Admissible q) : Representation ℂ (Outer q) (kappaSpace q hq) :=
  ConductorWidthInvolutionExtension.representation (graphAction q) (kappaRepresentation q hq)
    (kappaOperator q hq) (kappaOperator_square q hq) (etaCovariance q hq)

def eta (hq : Admissible q) : OrdinaryIrreducibleCharacter (Outer q) :=
  ConductorWidthInvolutionExtension.ordinary (graphAction q) (kappaRepresentation q hq)
    (kappaOperator q hq) (kappaOperator_square q hq) (etaCovariance q hq)
    (kappaRepresentation_irreducible q hq)

theorem eta_character (hq : Admissible q) :
    (eta q hq).character = (etaRepresentation q hq).character :=
  ConductorWidthInvolutionExtension.ordinary_character _ _ _ _ _ _

theorem eta_restriction (hq : Admissible q) (s : SU3 q) :
    (eta q hq).character (SemidirectProduct.inl s) = (kappaRepresentation q hq).character s :=
  ConductorWidthInvolutionExtension.ordinary_inl _ _ _ _ _ _ s

theorem eta_original_restriction_irreducible (hq : Admissible q) :
    IsIrreducible ((eta q hq).representation.comp
      (SemidirectProduct.inl : SU3 q →* Outer q)) :=
  ConductorWidthInvolutionExtension.ordinary_restriction_irreducible _ _ _ _ _ _

theorem eta_kernel_restriction_irreducible (hq : Admissible q) :
    IsIrreducible ((eta q hq).representation.comp (parity q).ker.subtype) := by
  apply (isIrreducible_comp_iff_of_surjective
    ((eta q hq).representation.comp (parity q).ker.subtype) (baseEquiv q).toMonoidHom
      (baseEquiv q).surjective).mp
  exact eta_original_restriction_irreducible q hq

theorem eta_outer_trace (hq : Admissible q) (s : SU3 q) :
    (eta q hq).character
      (SemidirectProduct.inr ConductorWidthInvolutionExtension.generator * SemidirectProduct.inl s) =
      LinearMap.trace ℂ (kappaSpace q hq) (kappaOperator q hq * kappaRepresentation q hq s) := by
  rw [eta_character]
  change LinearMap.trace ℂ (kappaSpace q hq) (etaRepresentation q hq
    (SemidirectProduct.inr ConductorWidthInvolutionExtension.generator * SemidirectProduct.inl s)) = _
  rw [map_mul]
  change LinearMap.trace ℂ (kappaSpace q hq)
    (ConductorWidthInvolutionExtension.representation _ _ _ _ _
      (SemidirectProduct.inr ConductorWidthInvolutionExtension.generator) *
      ConductorWidthInvolutionExtension.representation _ _ _ _ _ (SemidirectProduct.inl s)) = _
  rw [ConductorWidthInvolutionExtension.representation_generator,
    ConductorWidthInvolutionExtension.representation_inl]

theorem eta_exists_nonzero_outer (hq : Admissible q) :
    ∃ a : Outer q, parity q a ≠ 1 ∧ (eta q hq).character a ≠ 0 :=
  exists_nonzero_odd_trace_of_original_restriction q (eta q hq).representation
    (eta_original_restriction_irreducible q hq)

theorem odd_eq_generator_mul_inl (a : Outer q) (ha : parity q a ≠ 1) :
    ∃ s : SU3 q, a =
      SemidirectProduct.inr ConductorWidthInvolutionExtension.generator * SemidirectProduct.inl s := by
  have hr : a.right = ConductorWidthInvolutionExtension.generator := by
    apply Multiplicative.toAdd.injective
    have hx : a.right.toAdd = 0 ∨ a.right.toAdd = 1 :=
      (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) _
    rcases hx with hx | hx
    · exact False.elim (ha (Multiplicative.toAdd.injective hx))
    · exact hx
  refine ⟨(graphAction q ConductorWidthInvolutionExtension.generator).symm a.left, ?_⟩
  apply SemidirectProduct.ext
  · simp
  · simpa using hr

theorem eta_nonzero_odd (hq : Admissible q) :
    ∃ a : Outer q, parity q a = Multiplicative.ofAdd (1 : ZMod 2) ∧
      (eta q hq).character a ≠ 0 := by
  obtain ⟨a, ha, hv⟩ := eta_exists_nonzero_outer q hq
  obtain ⟨s, hs⟩ := odd_eq_generator_mul_inl q a ha
  refine ⟨a, ?_, hv⟩
  rw [hs]
  rfl

end Feit.ConductorWidthUnitary
