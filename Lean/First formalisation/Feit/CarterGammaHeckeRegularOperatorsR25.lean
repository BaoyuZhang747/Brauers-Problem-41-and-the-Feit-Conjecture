import Feit.CarterGammaMixedDescentR25
import Feit.CarterGammaReflectionParameterR25
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-! Unequal-parameter left and right operators on the free module of the SAME
relative Coxeter group. Quadratic relations are derived from descent toggling;
left/right commutation uses the actual original mixed-descent theorem and
odd-braid parameter compatibility. No evaluator, braid or PBW basis is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaHeckeRegularOperatorsR25

section Operators
variable {B W R : Type*} [Group W] [CommRing R]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (q : B → R)

def left (i : B) : Module.End R (W →₀ R) :=
  Finsupp.linearCombination R fun w =>
    if cs.IsLeftDescent w i then
      q i • Finsupp.single (cs.simple i * w) 1 + (q i - 1) • Finsupp.single w 1
    else Finsupp.single (cs.simple i * w) 1

def right (j : B) : Module.End R (W →₀ R) :=
  Finsupp.linearCombination R fun w =>
    if cs.IsRightDescent w j then
      q j • Finsupp.single (w * cs.simple j) 1 + (q j - 1) • Finsupp.single w 1
    else Finsupp.single (w * cs.simple j) 1

theorem left_single (i : B) (w : W) :
    left cs q i (Finsupp.single w 1) =
      if cs.IsLeftDescent w i then
        q i • Finsupp.single (cs.simple i * w) 1 + (q i - 1) • Finsupp.single w 1
      else Finsupp.single (cs.simple i * w) 1 := by
  simp only [left, Finsupp.linearCombination_single, one_smul]

theorem right_single (j : B) (w : W) :
    right cs q j (Finsupp.single w 1) =
      if cs.IsRightDescent w j then
        q j • Finsupp.single (w * cs.simple j) 1 + (q j - 1) • Finsupp.single w 1
      else Finsupp.single (w * cs.simple j) 1 := by
  simp only [right, Finsupp.linearCombination_single, one_smul]

theorem left_quadratic (i : B) :
    left cs q i * left cs q i = (q i - 1) • left cs q i + q i • 1 := by
  apply (Finsupp.basisSingleOne : Module.Basis W R (W →₀ R)).ext
  intro w
  change left cs q i (left cs q i (Finsupp.single w 1)) =
    (q i - 1) • left cs q i (Finsupp.single w 1) + q i • Finsupp.single w 1
  have ht : cs.IsLeftDescent (cs.simple i * w) i ↔ ¬cs.IsLeftDescent w i := by
    simpa only [CoxeterSystem.simple_mul_simple_cancel_left] using
      (cs.isLeftDescent_iff_not_isLeftDescent_mul (w := cs.simple i * w) (i := i))
  by_cases hd : cs.IsLeftDescent w i <;>
    simp only [left_single, ht, hd, not_true_eq_false, not_false_eq_true,
      if_true, if_false, map_add, map_smul, smul_add,
      CoxeterSystem.simple_mul_simple_cancel_left] <;> abel

theorem right_quadratic (j : B) :
    right cs q j * right cs q j = (q j - 1) • right cs q j + q j • 1 := by
  apply (Finsupp.basisSingleOne : Module.Basis W R (W →₀ R)).ext
  intro w
  change right cs q j (right cs q j (Finsupp.single w 1)) =
    (q j - 1) • right cs q j (Finsupp.single w 1) + q j • Finsupp.single w 1
  have ht : cs.IsRightDescent (w * cs.simple j) j ↔ ¬cs.IsRightDescent w j := by
    simpa only [CoxeterSystem.simple_mul_simple_cancel_right] using
      (cs.isRightDescent_iff_not_isRightDescent_mul (w := w * cs.simple j) (i := j))
  by_cases hd : cs.IsRightDescent w j <;>
    simp only [right_single, ht, hd, not_true_eq_false, not_false_eq_true,
      if_true, if_false, map_add, map_smul, smul_add,
      CoxeterSystem.simple_mul_simple_cancel_right] <;> abel

theorem left_single_eq_right_single (i j : B) (w : W)
    (he : cs.simple i * w = w * cs.simple j) (hq : q i = q j) :
    left cs q i (Finsupp.single w 1) = right cs q j (Finsupp.single w 1) := by
  have hh : cs.IsLeftDescent w i ↔ cs.IsRightDescent w j := by
    unfold CoxeterSystem.IsLeftDescent CoxeterSystem.IsRightDescent
    rw [he]
  rw [left_single, right_single]
  by_cases hd : cs.IsRightDescent w j
  · rw [if_pos (hh.mpr hd), if_pos hd, he, hq]
  · rw [if_neg (fun h => hd (hh.mp h)), if_neg hd, he]

end Operators

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterGammaCoxeterSystemR18 CarterGammaMixedDescentR25
open InvolutionWordLengthR17 FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
  (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
  (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)

local notation "H" => generated (simple C hBN hroot hgeo longest J rho T hT)
local notation "cs" => system C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen

theorem left_mul_right {R : Type*} [CommRing R] (q : T → R)
    (hodd : ∀ i j, ¬Even ((CarterGammaCoxeterPresentationR17.matrix
      C hBN hroot hgeo longest J rho T hT hlin) i j) → q i = q j) (i j : T) :
    left (cs) q i * right (cs) q j = right (cs) q j * left (cs) q i := by
  apply (Finsupp.basisSingleOne : Module.Basis H R (H →₀ R)).ext
  intro w
  change left (cs) q i (right (cs) q j (Finsupp.single w 1)) =
    right (cs) q j (left (cs) q i (Finsupp.single w 1))
  by_cases he : (cs).simple i * w = w * (cs).simple j
  · have hc : IsConj ((cs).simple i) ((cs).simple j) := by
      apply isConj_iff.mpr
      refine ⟨w⁻¹, ?_⟩
      calc
        w⁻¹ * (cs).simple i * (w⁻¹)⁻¹ = w⁻¹ * ((cs).simple i * w) := by group
        _ = w⁻¹ * (w * (cs).simple j) := by rw [he]
        _ = (cs).simple j := by group
    have hq := CarterGammaReflectionParameterR25.parameter_eq_of_isConj (cs) q hodd i j hc
    have hw := left_single_eq_right_single (cs) q i j w he hq
    have he' : (cs).simple i * (w * (cs).simple j) =
        (w * (cs).simple j) * (cs).simple j := by rw [← mul_assoc, he]
    have hv := left_single_eq_right_single (cs) q i j (w * (cs).simple j) he' hq
    rw [hw, right_single]
    split_ifs <;> simp only [map_add, map_smul, hw, hv]
  · have hl := leftDescent_mul_simple_iff C hBN hroot hgeo longest J hJ rho
      T hT hlin hext hgen w i j he
    have hr := rightDescent_simple_mul_iff C hBN hroot hgeo longest J hJ rho
      T hT hlin hext hgen w i j he
    by_cases hi : (cs).IsLeftDescent w i <;> by_cases hj : (cs).IsRightDescent w j <;>
      simp only [left_single, right_single, hl, hr, hi, hj, if_true, if_false,
        map_add, map_smul, smul_add, smul_smul, mul_assoc, mul_comm] <;> abel

end Feit.CarterGammaHeckeRegularOperatorsR25
