import Feit.OriginalHCSeriesExhaustionR50
import Feit.E6UnipotentSplitThirtyR46
import Feit.E8InvertedSplitClassicalLabelsR50

/-! Original E8 inverted-split series: finite HC exhaustion on actual characters.
The E6+A2 supports are toral, D4, E6[zeta3], E6[zeta3^2], in that order.
Published classification supplies the original label dictionaries; native finite
arithmetic plus mandatory inclusion and HC separation supplies exhaustion.
The independent Jordan/central-isotypy map is not assumed compatible with an
HC labelling. Selected labels preserve the prescribed original character.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8InvertedOriginalSeriesR50
open OriginalHCSeriesExhaustionR50

/-- Universal HC uniqueness and distinct literal cuspidal supports imply
separation of their actual character sets. -/
theorem support_separation {G I T : Type} [Group G]
    (support : I → T) (hSupport : Function.Injective support)
    (hc : T → Set (Irr G))
    (hUnique : ∀ s t chi, chi ∈ hc s → chi ∈ hc t → s = t) :
    Pairwise (fun i j => Disjoint (hc (support i)) (hc (support j))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro chi hi hj
  exact hij (hSupport (hUnique (support i) (support j) chi hi hj))

/-- The two cuspidal E6 labels remain different supports. -/
def e6Size : Fin 4 → ℕ
  | 0 => 25
  | 1 => 3
  | 2 => 1
  | 3 => 1

abbrev E6HCLabel (i : Fin 4) := Fin (e6Size i) × Fin 3
abbrev E6CentralLabel := E6UnipotentSplitThirtyR46.Label × Fin 3
abbrev E6Source (G : Type) [Group G] := Source G (Fin 4) E6HCLabel E6CentralLabel

theorem e6_hc_cards :
    Fintype.card (E6HCLabel 0) = 75 ∧ Fintype.card (E6HCLabel 1) = 9 ∧
    Fintype.card (E6HCLabel 2) = 3 ∧ Fintype.card (E6HCLabel 3) = 3 := by decide

theorem e6_hc_total : Fintype.card (Σ i, E6HCLabel i) = 90 := by decide

theorem e6_central_total : Fintype.card E6CentralLabel = 90 := by decide

theorem e6_card_equality :
    Fintype.card (Σ i, E6HCLabel i) = Fintype.card E6CentralLabel :=
  e6_hc_total.trans e6_central_total.symm

/-- Raw dictionaries for the SAME original series and centralizer.
The HC inclusion is a separate premise, before any cardinal argument. -/
def e6Source {G : Type} [Group G] {U T : Type}
    (series : Set (Irr G)) (support : Fin 4 → T) (hSupport : Function.Injective support)
    (hc : T → Set (Irr G))
    (hUnique : ∀ s t chi, chi ∈ hc s → chi ∈ hc t → s = t)
    (character : (i : Fin 4) → E6HCLabel i → Irr G)
    (hHC : ∀ i l, character i l ∈ hc (support i))
    (hInclusion : ∀ i l, character i l ∈ series)
    (hInjective : ∀ i, Function.Injective (character i))
    (jordan : series ≃ U) (centralLabels : U ≃ E6CentralLabel) : E6Source G where
  series := series
  hc := fun i => hc (support i)
  character := character
  in_support := hHC
  in_series := hInclusion
  distinct := hInjective
  separate := support_separation support hSupport hc hUnique
  jordan := jordan.trans centralLabels

variable {G : Type} [Group G]

theorem e6_bijective (P : E6Source G) : Function.Bijective P.actualMap :=
  P.actualMap_bijective e6_card_equality

def e6Selected (P : E6Source G) (chi : P.series) : Σ i, E6HCLabel i :=
  P.selectedLabel e6_card_equality chi

theorem e6_selected_character (P : E6Source G) (chi : P.series) :
    P.character (e6Selected P chi).1 (e6Selected P chi).2 = chi.val :=
  P.selected_character e6_card_equality chi

theorem e6_original_exhaustion (P : E6Source G) :
    Nat.card P.series = 90 ∧ P.series = {chi | ∃ i l, P.character i l = chi} :=
  ⟨P.original_card.trans e6_central_total, P.original_series_eq e6_card_equality⟩

/-- Individual counts are counts of actual HC character images, not models. -/
theorem e6_support_cards (P : E6Source G) :
    Nat.card (Set.range (P.character 0)) = 75 ∧
    Nat.card (Set.range (P.character 1)) = 9 ∧
    Nat.card (Set.range (P.character 2)) = 3 ∧
    Nat.card (Set.range (P.character 3)) = 3 := by
  have hc (i : Fin 4) : Nat.card (Set.range (P.character i)) = Fintype.card (E6HCLabel i) :=
    (Nat.card_congr (Equiv.ofInjective (P.character i) (P.distinct i))).symm.trans
      Nat.card_eq_fintype_card
  exact ⟨(hc 0).trans e6_hc_cards.1, (hc 1).trans e6_hc_cards.2.1,
    (hc 2).trans e6_hc_cards.2.2.1, (hc 3).trans e6_hc_cards.2.2.2⟩

theorem e6_original_property (P : E6Source G) (Q : Irr G → Prop)
    (hQ : ∀ i l, Q (P.character i l)) (chi : Irr G) (hchi : chi ∈ P.series) : Q chi :=
  P.original_property e6_card_equality Q hQ chi hchi


open E8InvertedSplitClassicalLabelsR50

/-- False is the principal support; true is the D4-cuspidal support. -/
def D5HCLabel : Bool → Type
  | false => D5Labels × A3Labels
  | true => Fin 2 × A3Labels

instance (i : Bool) : Fintype (D5HCLabel i) := by
  cases i
  · change Fintype (D5Labels × A3Labels)
    infer_instance
  · change Fintype (Fin 2 × A3Labels)
    infer_instance

abbrev D5CentralLabel := (D5Labels ⊕ Fin 2) × A3Labels
abbrev D5Source (G : Type) [Group G] := Source G Bool D5HCLabel D5CentralLabel

theorem d5_hc_cards :
    Fintype.card (D5HCLabel false) = 90 ∧ Fintype.card (D5HCLabel true) = 10 := by
  have hA : Fintype.card A3Labels = 5 := by
    rw [← Nat.card_eq_fintype_card]
    exact a3_labels_card
  constructor
  · rw [← Nat.card_eq_fintype_card]
    exact d5_a3_labels_card
  · change Fintype.card (Fin 2 × A3Labels) = 10
    rw [Fintype.card_prod, Fintype.card_fin, hA]

theorem d5_hc_total : Fintype.card (Σ i, D5HCLabel i) = 100 := by
  rw [Fintype.card_sigma, Fintype.sum_bool]
  rw [d5_hc_cards.1, d5_hc_cards.2]

theorem d5_central_total : Fintype.card D5CentralLabel = 100 := by
  have hD : Fintype.card D5Labels = 18 := by
    rw [← Nat.card_eq_fintype_card]
    exact d5_labels_card
  have hA : Fintype.card A3Labels = 5 := by
    rw [← Nat.card_eq_fintype_card]
    exact a3_labels_card
  change Fintype.card ((D5Labels ⊕ Fin 2) × A3Labels) = 100
  rw [Fintype.card_prod, Fintype.card_sum, hD, Fintype.card_fin, hA]

theorem d5_card_equality :
    Fintype.card (Σ i, D5HCLabel i) = Fintype.card D5CentralLabel :=
  d5_hc_total.trans d5_central_total.symm

/-- GM's two original D5 unipotent supports and the centralizer product labels
enter independently of the E8 HC maps whose exhaustion is being proved. -/
def d5Source {G : Type} [Group G] {U T : Type}
    (series : Set (Irr G)) (support : Bool → T) (hSupport : Function.Injective support)
    (hc : T → Set (Irr G))
    (hUnique : ∀ s t chi, chi ∈ hc s → chi ∈ hc t → s = t)
    (character : (i : Bool) → D5HCLabel i → Irr G)
    (hHC : ∀ i l, character i l ∈ hc (support i))
    (hInclusion : ∀ i l, character i l ∈ series)
    (hInjective : ∀ i, Function.Injective (character i))
    (jordan : series ≃ U) (centralLabels : U ≃ D5CentralLabel) : D5Source G where
  series := series
  hc := fun i => hc (support i)
  character := character
  in_support := hHC
  in_series := hInclusion
  distinct := hInjective
  separate := support_separation support hSupport hc hUnique
  jordan := jordan.trans centralLabels

theorem d5_bijective (P : D5Source G) : Function.Bijective P.actualMap :=
  P.actualMap_bijective d5_card_equality

def d5Selected (P : D5Source G) (chi : P.series) : Σ i, D5HCLabel i :=
  P.selectedLabel d5_card_equality chi

theorem d5_selected_character (P : D5Source G) (chi : P.series) :
    P.character (d5Selected P chi).1 (d5Selected P chi).2 = chi.val :=
  P.selected_character d5_card_equality chi

theorem d5_original_exhaustion (P : D5Source G) :
    Nat.card P.series = 100 ∧ P.series = {chi | ∃ i l, P.character i l = chi} :=
  ⟨P.original_card.trans d5_central_total, P.original_series_eq d5_card_equality⟩

theorem d5_support_cards (P : D5Source G) :
    Nat.card (Set.range (P.character false)) = 90 ∧
    Nat.card (Set.range (P.character true)) = 10 := by
  have hc (i : Bool) : Nat.card (Set.range (P.character i)) = Fintype.card (D5HCLabel i) :=
    (Nat.card_congr (Equiv.ofInjective (P.character i) (P.distinct i))).symm.trans
      Nat.card_eq_fintype_card
  exact ⟨(hc false).trans d5_hc_cards.1, (hc true).trans d5_hc_cards.2⟩

theorem d5_original_property (P : D5Source G) (Q : Irr G → Prop)
    (hQ : ∀ i l, Q (P.character i l)) (chi : Irr G) (hchi : chi ∈ P.series) : Q chi :=
  P.original_property d5_card_equality Q hQ chi hchi

#check support_separation
#check e6Size
#check e6_hc_cards
#check e6_hc_total
#check e6_central_total
#check e6_card_equality
#check e6Source
#check e6_bijective
#check e6Selected
#check e6_selected_character
#check e6_original_exhaustion
#check e6_support_cards
#check e6_original_property
#check D5HCLabel
#check d5_hc_cards
#check d5_hc_total
#check d5_central_total
#check d5_card_equality
#check d5Source
#check d5_bijective
#check d5Selected
#check d5_selected_character
#check d5_original_exhaustion
#check d5_support_cards
#check d5_original_property
end Feit.E8InvertedOriginalSeriesR50
