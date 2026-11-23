import Feit.WeightedStaircaseSupportR6
import Feit.FiniteSourceTwoColourTorusR6

/-! Reconstruct the literal staircase colour functions from the full weighted
support case split. This does not identify a geometric character label. -/

noncomputable section
open scoped Classical
namespace Feit.WeightedStaircaseColourR6
open WeightedScalarStabilizerR6 WeightedGraphSupportClassificationR6
open ScalarGraphFixedCosetsR6 WeightedStaircaseSupportR6 StaircaseYoungDiagramsR2

theorem diagram_eq_bot_of_card_zero {A : YoungDiagram} (h : A.card=0) : A=⊥ := by
  apply YoungDiagram.ext
  exact Finset.card_eq_zero.mp h

variable {L : Type*} [Field L]

theorem uniform_label_function (label : Lˣ → YoungDiagram) (k : ℕ)
    (hH : stabilizer (fun x => (label x).card)=rootsOfUnity k L)
    (lam : Lˣ) (hlam : lam ∈ support (fun x => (label x).card))
    (hstairs : ∀ x ∈ support (fun x => (label x).card), ∃ a, label x=staircase a)
    (horbit : ∀ x ∈ support (fun x => (label x).card),
      lam⁻¹*x ∈ stabilizer (fun y => (label y).card))
    (a : ℕ) (ha : label lam=staircase a) :
    label = fun x => if x ∈ OrdinaryUniformRootCosetR6.coset k lam then staircase a else ⊥ := by
  have hs := support_eq_coset_of_one_orbit (fun x => (label x).card) hlam horbit
  rw [hH] at hs
  funext x
  by_cases hx : x ∈ OrdinaryUniformRootCosetR6.coset k lam
  · rw [if_pos hx]
    exact (staircase_labels_constant_on_one_orbit label hlam hstairs horbit x
      (hs.symm ▸ hx)).trans ha
  · rw [if_neg hx]
    apply diagram_eq_bot_of_card_zero
    by_contra hn
    have hxs : x ∈ support (fun y => (label y).card) := hn
    rw [hs] at hxs
    exact hx hxs

theorem unequal_label_function (label : Lˣ → YoungDiagram) (k : ℕ)
    (hH : stabilizer (fun x => (label x).card)=rootsOfUnity k L)
    (z lam mu : Lˣ)
    (hlam : lam ∈ support (fun x => (label x).card))
    (hmu : mu ∈ support (fun x => (label x).card))
    (hnot : mu ∉ OrdinaryUniformRootCosetR6.coset k lam)
    (hgraph : ∀ x ∈ support (fun x => (label x).card),
      graphFixed (stabilizer (fun y => (label y).card)) z x)
    (hstairs : ∀ x ∈ support (fun x => (label x).card), ∃ a, label x=staircase a)
    (a b : ℕ) (ha : label lam=staircase a) (hb : label mu=staircase b) :
    label = FiniteSourceTwoColourTorusR6.scalarColour k lam a b := by
  let w : Lˣ → ℕ := fun x => (label x).card
  have hs := support_eq_double_coset w k hH z lam mu hlam hmu hnot hgraph
  have hm : mu ∈ OrdinaryUniformRootCosetR6.coset (2*k) lam := hs ▸ hmu
  have hu := large_coset_eq_small_union k lam mu hm hnot
  funext x
  unfold FiniteSourceTwoColourTorusR6.scalarColour
  by_cases hx : x ∈ OrdinaryUniformRootCosetR6.coset k lam
  · rw [if_pos hx]
    have hw : w x=w lam := weight_eq_of_same_coset w (by rw [hH]; exact hx)
    have hxs : x ∈ support w := by change w x ≠ 0; rw [hw]; exact hlam
    exact (staircase_eq_of_card_eq (hstairs x hxs) (hstairs lam hlam) hw).trans ha
  · rw [if_neg hx]
    by_cases hxlarge : x ∈ OrdinaryUniformRootCosetR6.coset (2*k) lam
    · rw [if_pos hxlarge]
      have hxmu : x ∈ OrdinaryUniformRootCosetR6.coset k mu := by
        rw [hu] at hxlarge
        exact hxlarge.resolve_left hx
      have hw : w x=w mu := weight_eq_of_same_coset w (by rw [hH]; exact hxmu)
      have hxs : x ∈ support w := hs.symm ▸ hxlarge
      exact (staircase_eq_of_card_eq (hstairs x hxs) (hstairs mu hmu) hw).trans hb
    · rw [if_neg hxlarge]
      apply diagram_eq_bot_of_card_zero
      by_contra hn
      exact hxlarge (hs ▸ hn)

end Feit.WeightedStaircaseColourR6
