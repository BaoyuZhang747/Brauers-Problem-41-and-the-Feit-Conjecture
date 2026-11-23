import Feit.B3LinearOriginalFieldRangesR46
import Feit.ScalarEndomorphismAbsoluteIrreducibilityR2

/-! Absolute irreducibility of the SAME B3 sign-projector range.
The already-derived scalar compression is transported through the full
original commutant equivalence to its literal range endomorphisms. The
retained Maschke/Hom-base-change theorem then gives every scalar extension;
absolute irreducibility is not a cited input. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearAbsoluteRangesR46
open Representation B3LinearSignProjectorsR46 RepresentationLiteralRangeCornerR14

variable {K A G V n : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
  [Group G] [Finite G] [AddCommGroup V] [Module K V] [Fintype n] [DecidableEq n]
  (rho : Representation K G V) (alpha : A ≃ₐ[K] IntertwiningMap rho rho)
  (eta : Matrix n n K →ₐ[K] A) (i : n) (c : A)
  (hc : c*c=1) (hcomm : ∀ M, Commute (eta M) c)
  (hspan : ∀ x : A, ∃ M N : Matrix n n K, x=eta M+eta N*c)

include hc hcomm hspan in
theorem literal_range_scalar :
    ∀ f : IntertwiningMap (alpha (originalProjector eta i c)).range.toRepresentation
      (alpha (originalProjector eta i c)).range.toRepresentation,
      ∃ a : K, f = a • 1 := by
  let p := originalProjector eta i c
  let e := alpha p
  have he : IsIdempotentElem e := (originalProjector_idempotent eta i c hc hcomm).map alpha
  have hscalar : ∀ z : he.Corner, ∃ a : K, z.val = a • e := by
    intro z
    obtain ⟨x,hx⟩ := z.property
    obtain ⟨a,ha⟩ := originalProjector_compress eta i c hc hcomm hspan (alpha.symm x)
    have hh := congrArg alpha ha
    change alpha (p * alpha.symm x * p) = alpha (a • p) at hh
    rw [map_mul,map_mul,alpha.apply_symm_apply,map_smul] at hh
    exact ⟨a,hx.symm.trans hh⟩
  intro f
  let E := cornerEquiv rho e he
  obtain ⟨a,ha⟩ := hscalar (E f)
  have hz : E f = scalarCorner (ρ := rho) (e := e) (he := he) a := Subtype.ext ha
  refine ⟨a,?_⟩
  have hh := congrArg E.symm hz
  simpa only [E,RingEquiv.symm_apply_apply,cornerEquiv_symm_scalar] using hh

variable (hind : ∀ M N : Matrix n n K, eta M+eta N*c=0 → M=0 ∧ N=0)

include hind in
theorem literal_range_nontrivial :
    Nontrivial (LinearMap.range (alpha (originalProjector eta i c)).toLinearMap) := by
  have hne : alpha (originalProjector eta i c) ≠ 0 := by
    intro hz
    apply originalProjector_ne_zero eta i c hind
    exact alpha.injective (hz.trans alpha.map_zero.symm)
  have hlin : (alpha (originalProjector eta i c)).toLinearMap ≠ 0 := by
    intro hz
    apply hne
    ext x
    exact LinearMap.congr_fun hz x
  exact (LinearMap.range (alpha (originalProjector eta i c)).toLinearMap).nontrivial_iff_ne_bot.mpr
    (fun hz => hlin (LinearMap.range_eq_bot.mp hz))

include hc hcomm hspan hind in
theorem original_range_absolutely_irreducible (L : Type*) [Field L] [Algebra K L] :
    IsIrreducible (IntegralReduction.baseChange (k := L)
      (alpha (originalProjector eta i c)).range.toRepresentation) := by
  letI : Nontrivial ↥(alpha (originalProjector eta i c)).range.toSubmodule := by
    change Nontrivial (LinearMap.range (alpha (originalProjector eta i c)).toLinearMap)
    exact literal_range_nontrivial rho alpha eta i c hind
  exact ScalarEndomorphismAbsoluteIrreducibilityR2.absolutely_irreducible_of_scalar_endomorphisms
    L _ (literal_range_scalar rho alpha eta i c hc hcomm hspan)

end Feit.B3LinearAbsoluteRangesR46
