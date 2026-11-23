import Feit.EvenDTrialityOriginalOuterDispatchR51
import Feit.EvenDTrialityOriginalLeviClassesR51

/-! The original split-D4 graph dispatch removes the A1^2 and A3 Levi
classes before the three remaining proof routes. The retained finite
outer-group and root certificates are composed here; none is recomputed.

The raw stability hypotheses are literal even-signed-permutation witnesses
for the SAME proper simple subset and the actual pure triality element.
They record the original model's Weyl-class covariance. They are not a
classification outcome, a selected matched pair or a family theorem.
Interpreting the actual centralizer/root datum and character stabilizer
remains an INTERNAL original application obligation. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDTrialityOriginalLeviExclusionR55
open EvenDTrialityOriginalOuterDispatchR51 EvenDTrialityOriginalLeviClassesR51
open EvenDOuterTrialityRootCertificateR44
open EvenDTrialityA2CocharactersR43 (sign)
open scoped Matrix BigOperators

theorem original_remaining_Levi
    {F : Type*} [Group F] (A : Subgroup (F × Graph))
    (hlarge : 2 < Nat.card (A.map (MonoidHom.snd F Graph)))
    (hnontrivial : ∃ k : Graph, k ≠ 1 ∧ (1, k) ∈ A)
    (I : Finset (Fin 4)) (hproper : I ≠ Finset.univ)
    (hstableA1 : ∀ j : Fin 3, I = a1SquaredSimple j → (1, triality) ∈ A →
      ∃ (p : Fin 4 → Fin 4) (s : Fin 4 → Bool),
        Function.Bijective p ∧ (∏ i, sign (s i)) = 1 ∧
        (a1SquaredRoots (trialityLabel j)).image (signedPermutation p s).mulVec =
          a1SquaredRoots j)
    (hstableA3 : ∀ j : Fin 3, I = a3Simple j → (1, triality) ∈ A →
      ∃ (p : Fin 4 → Fin 4) (s : Fin 4 → Bool),
        Function.Bijective p ∧ (∏ i, sign (s i)) = 1 ∧
        ((signedPermutation p s).mulVec (a3Normal (trialityLabel j)) = a3Normal j ∨
          (signedPermutation p s).mulVec (a3Normal (trialityLabel j)) = -a3Normal j)) :
    (1, triality) ∈ A ∧
      (I = ∅ ∨ (∃ i, I = {i}) ∨ (∃ j, I = {1, outerNode j}) ∨ I = {0, 2, 3}) := by
  have hpure := original_pure_triality A hlarge hnontrivial
  refine ⟨hpure, ?_⟩
  rcases proper_simple_subset I hproper with h0 | h1 | h2 | h12 | h13 | h3
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · obtain ⟨j, hj⟩ := h12
    obtain ⟨p, s, hp, hs, he⟩ := hstableA1 j hj hpure
    exact False.elim (triality_has_no_fixed_class j
      (a1_squared_classes_distinct p s hp hs (trialityLabel j) j he))
  · exact Or.inr (Or.inr (Or.inr h13))
  · obtain ⟨j, hj⟩ := h3
    obtain ⟨p, s, hp, hs, he⟩ := hstableA3 j hj hpure
    exact False.elim (triality_has_no_fixed_class j
      (a3_classes_distinct p s hp hs (trialityLabel j) j he))

end Feit.EvenDTrialityOriginalLeviExclusionR55
