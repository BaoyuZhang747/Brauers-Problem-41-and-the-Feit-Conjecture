import Feit.EvenDTrialityToralLatticeBindingR44
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Original D4 A2 Case 2. A graph-three class correction fixes the selected
positive A2 roots. Its actual lattice norm lies in their integral span.
Evaluation on the SAME fixed torus parameter yields coordinate cubes one
in characteristic two. Pinned graph fixity or order three is not assumed. -/
set_option Elab.async false
-- These are the retained R44 finite-certificate bounds, not worker limits.
set_option maxRecDepth 16384
set_option maxHeartbeats 800000

namespace Feit.EvenDTrialityA2OriginalNormR51
open EvenDOuterTrialityRootCertificateR44 EvenDTrialityToralLatticeBindingR44
open scoped Matrix BigOperators

/-- Exact finite root calculation for both outer-three orientations. -/
theorem original_A2_norm_columns :
    ∀ (p : Fin 4 → Fin 4) (s : Fin 4 → Bool) (reverse : Bool),
      Function.Bijective p →
      (∏ j, EvenDTrialityA2CocharactersR43.sign (s j)) = 1 →
      let A := outerNumerator p s reverse
      A * A * A = 8 • (1 : Mat) →
      A.mulVec ![1,-1,0,0] = 2 • (![1,-1,0,0] : Vec) →
      A.mulVec ![0,1,-1,0] = 2 • (![0,1,-1,0] : Vec) →
      ∀ j, normNumerator A 3 j = 0 ∧
        normNumerator A 0 j + normNumerator A 1 j + normNumerator A 2 j = 0 := by
  intro p s reverse
  dsimp only
  revert reverse s p
  letI : DecidableEq Vec := Fintype.decidablePiFintype
  letI : DecidableEq Mat := Fintype.decidablePiFintype
  decide

/-- Clear the actual twice-action denominator using the SAME injective
character-lattice coordinates. The coefficients are literal norm columns. -/
theorem original_lattice_norm_in_roots
    {L : Type} [AddCommGroup L]
    (A : Mat) (a : L →+ L) (e : L →+ QVec) (he : Function.Injective e)
    (weights : Fin 4 → L) (hweights : ∀ i, e (weights i) = Pi.single i 1)
    (hact : ∀ l, (castMatrix A).mulVec (e l) = 2 • e (a l))
    (hcolumns : ∀ j, normNumerator A 3 j = 0 ∧
      normNumerator A 0 j + normNumerator A 1 j + normNumerator A 2 j = 0)
    (i : Fin 4) :
    4 • (weights i + a (weights i) + a (a (weights i))) =
      (normNumerator A 0 i) • (weights 0 - weights 1) -
        (normNumerator A 2 i) • (weights 1 - weights 2) := by
  apply he
  rw [map_nsmul, ← norm_on_lattice A a e hact (weights i), hweights,
    Matrix.mulVec_single_one]
  rw [map_sub, map_zsmul, map_zsmul, map_sub, map_sub, hweights, hweights, hweights]
  have hsum : (normNumerator A 0 i : ℚ) + (normNumerator A 1 i : ℚ) +
      (normNumerator A 2 i : ℚ) = 0 := by exact_mod_cast (hcolumns i).2
  ext j
  fin_cases j <;>
    simp [castMatrix, Matrix.col_apply, Pi.single_apply, (hcolumns i).1] <;> linarith

private theorem fourth_one {K : Type} [Field K] [CharP K 2]
    (x : Kˣ) (hx : x ^ 4 = 1) : x = 1 := by
  apply Units.ext
  change (x : K) = 1
  apply CharTwo.sq_injective
  apply CharTwo.sq_injective
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, ← pow_mul,
    show (2 : ℕ) * 2 = 4 by decide, one_pow] using
    congrArg (fun u : Kˣ => (u : K)) hx

/-- The actual class-fixed parameter is trivial on the selected A2 roots.
The norm calculation proves all four coordinate cubes are one; the Spin
point-coordinate injection and subsequent parameter normalization remain
the precise original geometric application, not new premises here. -/
theorem original_coordinate_cubes
    {L K : Type} [AddCommGroup L] [Field K] [CharP K 2]
    (p : Fin 4 → Fin 4) (s : Fin 4 → Bool) (reverse : Bool)
    (hp : Function.Bijective p)
    (hs : (∏ j, EvenDTrialityA2CocharactersR43.sign (s j)) = 1)
    (hcube : outerNumerator p s reverse * outerNumerator p s reverse *
      outerNumerator p s reverse = 8 • (1 : Mat))
    (hroot1 : (outerNumerator p s reverse).mulVec ![1,-1,0,0] =
      2 • (![1,-1,0,0] : Vec))
    (hroot2 : (outerNumerator p s reverse).mulVec ![0,1,-1,0] =
      2 • (![0,1,-1,0] : Vec))
    (a : L →+ L) (e : L →+ QVec) (he : Function.Injective e)
    (weights : Fin 4 → L) (hweights : ∀ i, e (weights i) = Pi.single i 1)
    (hact : ∀ l, (castMatrix (outerNumerator p s reverse)).mulVec (e l) = 2 • e (a l))
    (t : Multiplicative L →* Kˣ)
    (hfixed : ∀ l, t (Multiplicative.ofAdd (a l)) = t (Multiplicative.ofAdd l))
    (ht1 : t (Multiplicative.ofAdd (weights 0 - weights 1)) = 1)
    (ht2 : t (Multiplicative.ofAdd (weights 1 - weights 2)) = 1) :
    ∀ i, t (Multiplicative.ofAdd (weights i)) ^ 3 = 1 := by
  intro i
  let v := weights i + a (weights i) + a (a (weights i))
  have hv := original_lattice_norm_in_roots (outerNumerator p s reverse)
    a e he weights hweights hact
    (original_A2_norm_columns p s reverse hp hs hcube hroot1 hroot2) i
  have ht : t (Multiplicative.ofAdd v) = t (Multiplicative.ofAdd (weights i)) ^ 3 := by
    simp only [v, ofAdd_add, map_mul, hfixed, pow_succ, pow_two,
      pow_one, pow_zero, mul_one, one_mul]
  have hfour : t (Multiplicative.ofAdd v) ^ 4 = 1 := by
    rw [← map_pow, ← ofAdd_nsmul]
    change t (Multiplicative.ofAdd (4 • (weights i + a (weights i) + a (a (weights i))))) = 1
    rw [hv, ofAdd_sub, map_div, ofAdd_zsmul,
      ofAdd_zsmul, map_zpow, map_zpow, ht1, ht2, one_zpow, one_zpow,
      one_div_one]
  apply fourth_one
  rw [← ht]
  exact hfour

end Feit.EvenDTrialityA2OriginalNormR51
