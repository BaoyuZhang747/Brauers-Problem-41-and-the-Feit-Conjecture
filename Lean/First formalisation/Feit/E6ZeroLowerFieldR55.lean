import Feit.E6OriginalLowerConclusionR38

/-! EZ6-4/5 uses one base character, trivial on the actual diagonal
factor. Every subsequent conclusion concerns the SAME extension Y of
that character. Delta intersect S is retained literally; no assertion
that Delta has order three is made. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroLowerFieldR55

/-- Construct the base once. Its field and invariance under each actual
actor follow from the same L/Delta coordinates, without requiring that
the actor centralize Delta. -/
theorem exists_invariant_base
    {G : Type*} [Group G] (L Delta : Subgroup G)
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : G) (d : G))
    (hdisjoint : L ⊓ Delta = ⊥) (lam : L →* ℂˣ) :
    ∃ beta : (L ⊔ Delta : Subgroup G) →* ℂˣ,
      (∀ l : L, beta (Subgroup.inclusion le_sup_left l) = lam l) ∧
      (∀ d : Delta, beta (Subgroup.inclusion le_sup_right d) = 1) ∧
      characterField (fun x => (beta x : ℂ)) =
        characterField (fun l => (lam l : ℂ)) ∧
      ∀ h : G, h ∈ Subgroup.centralizer (L : Set G) →
        h ∈ Subgroup.normalizer (Delta : Set G) →
        h ∈ Subgroup.normalizer ((L ⊔ Delta : Subgroup G) : Set G) ∧
          ∀ x : (L ⊔ Delta : Subgroup G), ∀ hx : h * (x : G) * h⁻¹ ∈ L ⊔ Delta,
            beta ⟨h * (x : G) * h⁻¹,hx⟩ = beta x := by
  obtain ⟨beta,hL,hDelta,hfield⟩ :=
    E6OriginalBaseLineR38.exists_base_line L Delta hc hdisjoint lam
  refine ⟨beta,hL,hDelta,hfield,?_⟩
  intro h hhL hhDelta
  exact E6OriginalBaseLineR38.invariant L Delta hc h hhL hhDelta lam beta hL hDelta

/-- The constructed carrier intersection gives properness and the exact
field of its SAME lower character. The original diagonal kernel is kept
as Delta intersect S, including higher three-power diagonal orders. -/
theorem same_line_lower_conclusions
    {G : Type*} [Group G] (H S D L Delta : Subgroup G)
    [IsMulCommutative L] [IsMulCommutative Delta]
    (hSD : S ≤ D) (hLS : L ≤ S)
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : G) (d : G))
    (hCH : L ⊔ Delta ≤ H) (hHD : H ⊓ D = L ⊔ Delta)
    (hnoncomm : ¬ IsMulCommutative S)
    (lam : L →* ℂˣ) (beta : (L ⊔ Delta : Subgroup G) →* ℂˣ)
    (Y : H →* ℂˣ)
    (hY : ∀ c : (L ⊔ Delta : Subgroup G), Y (Subgroup.inclusion hCH c) = beta c)
    (hbeta : ∀ l : L, beta (Subgroup.inclusion le_sup_left l) = lam l)
    (hfield : characterField (fun c => (beta c : ℂ)) =
      characterField (fun l => (lam l : ℂ))) :
    H ⊓ S = L ⊔ (Delta ⊓ S) ∧
      H ⊓ S < S ∧
      characterField (fun x : (H ⊓ S : Subgroup G) =>
        (Y (Subgroup.inclusion inf_le_left x) : ℂ)) =
          characterField (fun l => (lam l : ℂ)) := by
  have hcap : H ⊓ S = (L ⊔ Delta) ⊓ S := by
    calc
      H ⊓ S = (H ⊓ D) ⊓ S := by rw [inf_assoc,inf_eq_right.mpr hSD]
      _ = (L ⊔ Delta) ⊓ S := by rw [hHD]
  have hMC : H ⊓ S ≤ L ⊔ Delta := by rw [hcap]; exact inf_le_left
  refine ⟨hcap.trans (E6OriginalLowerConclusionR38.lower_intersection L Delta S hLS hc),?_,?_⟩
  · exact E6OriginalLowerConclusionR38.lower_proper H S L Delta hc hMC hnoncomm
  · exact E6OriginalLowerConclusionR38.lower_field H S (L ⊔ Delta) L hCH
      le_sup_left hLS hMC lam beta Y hY hbeta hfield

end Feit.E6ZeroLowerFieldR55
