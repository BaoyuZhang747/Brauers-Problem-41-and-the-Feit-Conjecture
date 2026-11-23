import Feit.CarterGammaExtremeRayR17
import Feit.CarterGammaWeylCovarianceR17

/-! A first sign crossing deletes one letter from a literal word of actual
extreme Gamma reflections. The equality is in the original Weyl group;
neither a Coxeter presentation nor a minimum-length function is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaWordDeletionR17

namespace Word
variable {B R W : Type*} [Group W]
  (s : B → W) (act : B → Equiv.Perm R) (reflection : R → W)
  (hconj : ∀ i r, reflection (act i r) = s i * reflection r * (s i)⁻¹)

include hconj in
theorem reflection_word (word : List B) (r : R) :
    reflection ((word.map act).prod r) =
      (word.map s).prod * reflection r * ((word.map s).prod)⁻¹ := by
  induction word with
  | nil => simp
  | cons i word ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rw [hconj, ih]
    group

include hconj in
theorem erase_of_negative (positive : R → Prop)
    (hsq : ∀ i, s i * s i = 1)
    (hcross : ∀ i r, positive r → ¬ positive (act i r) → reflection r = s i)
    (word : List B) (r : R) (hr : positive r)
    (hn : ¬ positive ((word.map act).prod r)) :
    ∃ j : ℕ, j < word.length ∧
      ((word.eraseIdx j).map s).prod = (word.map s).prod * reflection r := by
  revert hn
  induction word with
  | nil =>
    intro hn
    exact (hn (by simpa using hr)).elim
  | cons i word ih =>
    intro hn
    by_cases hp : positive ((word.map act).prod r)
    · have hc : reflection ((word.map act).prod r) = s i :=
        hcross i _ hp (by simpa only [List.map_cons, List.prod_cons,
          Equiv.Perm.mul_apply] using hn)
      have he : (word.map s).prod * reflection r = s i * (word.map s).prod := by
        apply (mul_inv_eq_iff_eq_mul).mp
        exact (reflection_word s act reflection hconj word r).symm.trans hc
      refine ⟨0, by simp, ?_⟩
      simp only [List.eraseIdx_cons_zero, List.map_cons, List.prod_cons]
      rw [mul_assoc, he, ← mul_assoc, hsq, one_mul]
    · obtain ⟨j, hj, he⟩ := ih hp
      refine ⟨j + 1, by simpa only [List.length_cons] using Nat.succ_lt_succ hj, ?_⟩
      simp only [List.eraseIdx_cons_succ, List.map_cons, List.prod_cons, he, mul_assoc]
end Word

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWeylCovarianceR17
open PositiveExtremeRayR17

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

def simpleAction (i : T) : Equiv.Perm {q // q ∈ relativeGamma C hgeo longest J rho} := by
  let f : {q // q ∈ relativeGamma C hgeo longest J rho} →
      {q // q ∈ relativeGamma C hgeo longest J rho} := fun r =>
    ⟨action C hBN hroot hgeo longest J rho i (hT i i.property) r, by
      exact (action_image C hBN hroot hgeo longest J rho i
        (hT i i.property)).subset ⟨r.val, r.property, rfl⟩⟩
  exact {
    toFun := f
    invFun := f
    left_inv := fun r => Subtype.ext
      (action_involutive C hBN hroot hgeo longest J rho i (hT i i.property) r)
    right_inv := fun r => Subtype.ext
      (action_involutive C hBN hroot hgeo longest J rho i (hT i i.property) r) }

theorem word_action_val (word : List T)
    (r : {q // q ∈ relativeGamma C hgeo longest J rho}) :
    (((word.map (simpleAction C hBN hroot hgeo longest J rho T hT)).prod r).val) =
      (word.map (fun i : T => action C hBN hroot hgeo longest J rho i
        (hT i i.property))).prod r.val := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    simp only [List.map_cons, List.prod_cons]
    change action C hBN hroot hgeo longest J rho i (hT i i.property)
        (((word.map (simpleAction C hBN hroot hgeo longest J rho T hT)).prod r).val) =
      action C hBN hroot hgeo longest J rho i (hT i i.property)
        ((word.map (fun i : T => action C hBN hroot hgeo longest J rho i
          (hT i i.property))).prod r.val)
    rw [ih]

include hJ in
theorem erase_of_negative
    (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (word : List T) (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hp : q ∈ positiveRelativeGamma C hgeo longest J rho)
    (hn : (word.map (fun i : T => action C hBN hroot hgeo longest J rho i
      (hT i i.property))).prod q ∉ positiveRelativeGamma C hgeo longest J rho) :
    ∃ j : ℕ, j < word.length ∧
      ((word.eraseIdx j).map (fun i : T => chosenWeyl C hBN hroot hgeo longest J rho i
        (hT i i.property))).prod =
      (word.map (fun i : T => chosenWeyl C hBN hroot hgeo longest J rho i
        (hT i i.property))).prod * chosenWeyl C hBN hroot hgeo longest J rho q hq := by
  let s := fun i : T => chosenWeyl C hBN hroot hgeo longest J rho i (hT i i.property)
  let a := simpleAction C hBN hroot hgeo longest J rho T hT
  let reflection := fun r : {q // q ∈ relativeGamma C hgeo longest J rho} =>
    chosenWeyl C hBN hroot hgeo longest J rho r r.property
  let positive := fun r : {q // q ∈ relativeGamma C hgeo longest J rho} =>
    r.val ∈ positiveRelativeGamma C hgeo longest J rho
  have hs : ∀ i, s i * s i = 1 := by
    intro i
    simpa only [pow_two] using
      (chosen_spec C hBN hroot hgeo longest J rho i (hT i i.property)).1
  have hc : ∀ i r, reflection (a i r) = s i * reflection r * (s i)⁻¹ := by
    intro i r
    exact chosenWeyl_conjugate C hBN hroot hgeo longest J hJ rho r r.property
      (s i) (chosen_pair C hBN hroot hgeo longest J rho i (hT i i.property))
  have hx : ∀ i r, positive r → ¬ positive (a i r) → reflection r = s i := by
    intro i r hr hn
    obtain ⟨c, hc, he⟩ := CarterGammaExtremeRayR17.inverted_mem_positive_ray
      C hBN hroot hgeo longest J hJ rho i (hT i i.property)
      (hext i i.property) r hr hn
    apply chosenWeyl_eq_of_span_eq C hBN hroot hgeo longest J hJ rho
      r i r.property (hT i i.property)
    rw [he, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (ne_of_gt hc))]
  have hneg : ¬ positive ((word.map a).prod ⟨q, hq⟩) := by
    change (((word.map (simpleAction C hBN hroot hgeo longest J rho T hT)).prod
      ⟨q, hq⟩).val) ∉ positiveRelativeGamma C hgeo longest J rho
    rw [word_action_val]
    exact hn
  exact Word.erase_of_negative s a reflection hc positive hs hx word ⟨q, hq⟩ hp hneg

end Feit.CarterGammaWordDeletionR17
