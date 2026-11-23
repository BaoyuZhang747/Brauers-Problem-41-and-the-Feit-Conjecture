import Feit.E7A1D6OriginalRationalModelR57
import Mathlib.RepresentationTheory.Character
import Mathlib.Algebra.BigOperators.Finprod

/-! Apply the original adjoint character's radical sum to the SAME rational
realization. Mathlib's existing invariant-dimension formula gives zero
fixed vectors in its chosen complex coordinates. Actual proper radicals,
cuspidality of the prescribed character and Geck realization stay explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalCuspidalCharacterR57
open Representation E7A1D6OriginalRationalModelR57

variable {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- A zero sum of the actual character over the actual radical kills the
fixed space of its same rational model after the chosen scalar extension. -/
theorem original_radical_fixed_zero
    (R : Representation ℚ G V) (psi : G → ℂ)
    (htrace : (fun g => algebraMap ℚ ℂ (R.character g)) = psi)
    (U : Subgroup G) (hsum : (∑ᶠ u : U, psi u.val) = 0)
    (v : Fin (Module.finrank ℚ V) → ℂ)
    (hv : ∀ u : U,
      coordinateScalarExtension (algebraMap ℚ ℂ) (coordinates R) u.val v = v) :
    v = 0 := by
  classical
  letI : Fintype U := Fintype.ofFinite U
  let rho := coordinateScalarExtension (algebraMap ℚ ℂ) (coordinates R)
  let tau : Representation ℂ U (Fin (Module.finrank ℚ V) → ℂ) := rho.comp U.subtype
  have hchar : rho.character = psi := original_source_affords R psi htrace
  have hsum' : ∑ u : U, tau.character u = 0 := by
    change (∑ u : U, rho.character u.val) = 0
    rw [hchar]
    simpa only [finsum_eq_sum_of_fintype] using hsum
  letI : Invertible (Nat.card U : ℂ) := invertibleOfNonzero (by
    exact_mod_cast (Nat.card_pos : 0 < Nat.card U).ne')
  have hdim : (Module.finrank ℂ (Representation.invariants tau) : ℂ) = 0 := by
    rw [← Representation.card_inv_mul_sum_char_eq_finrank tau, hsum', mul_zero]
  have hzero : Module.finrank ℂ (Representation.invariants tau) = 0 := by
    exact_mod_cast hdim
  letI : Subsingleton (Representation.invariants tau) :=
    (Module.finrank_eq_zero_iff_of_free ℂ (Representation.invariants tau)).mp hzero
  have hv' : v ∈ Representation.invariants tau := hv
  exact congrArg Subtype.val (Subsingleton.elim (⟨v, hv'⟩ : Representation.invariants tau) 0)

end Feit.E7A1D6OriginalCuspidalCharacterR57
