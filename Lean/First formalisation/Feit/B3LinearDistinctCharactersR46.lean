import Feit.B3LinearDistinctSignRangesR46
import Feit.CharacterEquivalence

/-! Distinctness of the actual complex characters of the two sign ranges.
The negative-source span/independence are derived from the same positive
matrix dictionary. Both irreducibilities follow from the proved primitive
projectors; actual character orthogonality then rules out equality. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearDistinctCharactersR46
open Representation B3LinearSignProjectorsR46 B3LinearDistinctSignRangesR46

section Signs
variable {K A n : Type*} [Field K] [Ring A] [Algebra K A]
  [Fintype n] [DecidableEq n] (eta : Matrix n n K →ₐ[K] A) (c : A)

theorem negative_span
    (hspan : ∀ x : A, ∃ M N : Matrix n n K, x=eta M+eta N*c) (x : A) :
    ∃ M N : Matrix n n K, x=eta M+eta N*(-c) := by
  obtain ⟨M,N,hx⟩ := hspan x
  refine ⟨M,-N,?_⟩
  simpa only [map_neg,neg_mul_neg] using hx

theorem negative_independent
    (hind : ∀ M N : Matrix n n K, eta M+eta N*c=0 → M=0 ∧ N=0)
    (M N : Matrix n n K) (h : eta M+eta N*(-c)=0) : M=0 ∧ N=0 := by
  have hraw : eta M+eta (-N)*c=0 := by
    simpa only [map_neg,neg_mul,mul_neg] using h
  obtain ⟨hM,hN⟩ := hind M (-N) hraw
  exact ⟨hM,neg_eq_zero.mp hN⟩
end Signs

variable {A G V n : Type*} [Ring A] [Algebra ℂ A] [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Fintype n] [DecidableEq n]
  (rho : Representation ℂ G V) (alpha : A ≃ₐ[ℂ] IntertwiningMap rho rho)
  (eta : Matrix n n ℂ →ₐ[ℂ] A) (i : n) (c : A)
  (hc : c*c=1) (hcomm : ∀ M, Commute (eta M) c)
  (hspan : ∀ x : A, ∃ M N : Matrix n n ℂ, x=eta M+eta N*c)
  (hind : ∀ M N : Matrix n n ℂ, eta M+eta N*c=0 → M=0 ∧ N=0)

include hc hcomm hspan hind in
theorem original_sign_characters_distinct :
    (alpha (originalProjector eta i (-c))).range.toRepresentation.character ≠
      (alpha (originalProjector eta i c)).range.toRepresentation.character := by
  letI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hminus : (-c)*(-c)=1 := by simpa using hc
  have hp := originalProjector_primitive eta i c hc hcomm hspan hind
  have hm := originalProjector_primitive eta i (-c) hminus
    (fun M => (hcomm M).neg_right) (negative_span eta c hspan)
    (negative_independent eta c hind)
  letI := SimplePrimitiveRangeEquivalenceR18.range_irreducible_of_ringEquiv
    rho alpha.toRingEquiv (originalProjector eta i c) hp
  letI := SimplePrimitiveRangeEquivalenceR18.range_irreducible_of_ringEquiv
    rho alpha.toRingEquiv (originalProjector eta i (-c)) hm
  intro heq
  exact original_sign_ranges_not_equivalent rho alpha eta i c hc hcomm hspan hind
    (Feit.nonempty_representationEquiv_of_character_eq _ _ heq)

end Feit.B3LinearDistinctCharactersR46
