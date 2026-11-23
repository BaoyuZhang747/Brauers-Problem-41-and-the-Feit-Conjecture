import Feit.E7D4OriginalAdjointParentsR45

/-! Produce the coherent regular/adjoint character identity from ordinary
central-quotient series membership and SAME Deligne-Lusztig pairings.
GM 2.3.16 supplies the connected-kernel isotypy DL identity, Jordan's
uniform pairing formula identifies the two projections, and GM 4.4.23
supplies injectivity for the classical D4*A1*A1 centralizer. The source
contains no equality of chosen character labels or trace functions.
The concrete quotient and applicability of these published input clauses
remain explicit. This does not reconstruct Jordan decomposition. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7D4OriginalAdjointAlignmentR46

variable {H D I W : Type} [Group H] [Group D]
  (q : H →* D) (hq : Function.Surjective q)
  (regular : I → Irr H) (adjoint : I → Irr D)
  (projection : I → W → ℂ) (hinjective : Function.Injective projection)
  (pairing : Irr H → W → ℂ)
  (hregular : ∀ i, pairing (regular i) = projection i)
  (hadjoint : ∀ i, pairing (Irr.ofOrdinary ((adjoint i).realization.pullback q hq)) = projection i)
  (hseries : ∀ i, ∃ j, regular j = Irr.ofOrdinary ((adjoint i).realization.pullback q hq))

include hinjective hregular hadjoint hseries in
/-- The common uniform pairings determine the actual regular label. -/
theorem original_character_alignment (i : I) :
    regular i = Irr.ofOrdinary ((adjoint i).realization.pullback q hq) := by
  obtain ⟨j,hj⟩ := hseries i
  have hprojection : projection j = projection i := by
    rw [←hregular j,hj,hadjoint i]
  have hji : j=i := hinjective hprojection
  simpa only [hji] using hj

include hinjective hregular hadjoint hseries in
theorem original_trace_alignment (i : I) (h : H) :
    regular i h = adjoint i (q h) := by
  rw [original_character_alignment q hq regular adjoint projection hinjective pairing
    hregular hadjoint hseries i]
  change (adjoint i).realization.character (q h) = adjoint i (q h)
  exact congrFun (adjoint i).realization_character (q h)

include hinjective hregular hadjoint hseries in
/-- The actual commutative cover diagram gives the restricted trace needed
by the whole98 caller, without a separate character-correspondence premise. -/
theorem original_cover_trace {N : Type} [Group N] (M : Subgroup H)
    (e : N ≃* M) (S : Subgroup D) (pi : N →* S)
    (hdiagram : ∀ n, q (M.subtype (e n)) = S.subtype (pi n))
    (i : I) (m : M) :
    regular i (M.subtype m) = adjoint i (pi (e.symm m)) := by
  have hd := hdiagram (e.symm m)
  rw [e.apply_symm_apply] at hd
  exact (original_trace_alignment q hq regular adjoint projection hinjective pairing
    hregular hadjoint hseries i (M.subtype m)).trans (congrArg (adjoint i) hd)

end Feit.E7D4OriginalAdjointAlignmentR46
