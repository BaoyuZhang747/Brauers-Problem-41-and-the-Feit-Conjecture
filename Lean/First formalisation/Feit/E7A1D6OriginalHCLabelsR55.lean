import Feit.E7OddConnectedInvolutionSeriesR39

/-! Compose the precise full-centralizer unipotent and Jordan correspondences,
then prove that the SAME two HC character maps exhaust the original series.
No cardinality or exhaustion result is an input. Actual root, centralizer and
HC source interpretation remains an explicit original application boundary. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalHCLabelsR55
open E7OddConnectedInvolutionSeriesR39

section Jordan
variable {G A B Z : Type*} [Group G] [Group A] [Group B] [Group Z]
  [Finite G] [Finite A] [Finite B] [Finite Z]
  (E : Set (Irr G)) (UA : Set (Irr A)) (UB : Set (Irr B)) (UZ : Set (Irr Z))
  (a1 : Fin 2 ≃ UA) (d6 : (D6PrincipalLabels ⊕ B2Labels) ≃ UB)
  (isogeny : (UA × UB) ≃ UZ) (jordan : E ≃ UZ)

/-- The full rational centralizer, rather than its finite covering image. -/
def jordanLabels : SeriesLabels ≃ E :=
  ((Equiv.prodCongr a1 d6).trans isogeny).trans jordan.symm

include a1 d6 isogeny jordan in
theorem series_card : Nat.card E = 84 :=
  (Nat.card_congr (jordanLabels E UA UB UZ a1 d6 isogeny jordan)).symm.trans
    series_labels_card
end Jordan

section HC
variable {G : Type*} [Group G] [Finite G]
  (principal : (Fin 2 × D6PrincipalLabels) → Irr G)
  (nonlinear : (Fin 2 × B2Labels) → Irr G)

/-- One character is selected, retaining its original HC source index. -/
def hcCharacter : SeriesLabels → Irr G
  | (a, Sum.inl l) => principal (a, l)
  | (a, Sum.inr l) => nonlinear (a, l)

theorem hcCharacter_injective
    (hp : Function.Injective principal) (hn : Function.Injective nonlinear)
    (hcross : ∀ x y, principal x ≠ nonlinear y) :
    Function.Injective (hcCharacter principal nonlinear) := by
  rintro ⟨a, l | l⟩ ⟨b, m | m⟩ he
  · have h := hp he
    cases h
    rfl
  · exact False.elim (hcross (a, l) (b, m) he)
  · exact False.elim (hcross (b, m) (a, l) he.symm)
  · have h := hn he
    cases h
    rfl

variable (E : Set (Irr G))
  (hpE : ∀ x, principal x ∈ E) (hnE : ∀ x, nonlinear x ∈ E)

def hcMap : SeriesLabels → E
  | (a, Sum.inl l) => ⟨principal (a, l), hpE (a, l)⟩
  | (a, Sum.inr l) => ⟨nonlinear (a, l), hnE (a, l)⟩

variable {A B Z : Type*} [Group A] [Group B] [Group Z]
  [Finite A] [Finite B] [Finite Z]
  (UA : Set (Irr A)) (UB : Set (Irr B)) (UZ : Set (Irr Z))
  (a1 : Fin 2 ≃ UA) (d6 : (D6PrincipalLabels ⊕ B2Labels) ≃ UB)
  (isogeny : (UA × UB) ≃ UZ) (jordan : E ≃ UZ)
  (hp : Function.Injective principal) (hn : Function.Injective nonlinear)
  (hcross : ∀ x y, principal x ≠ nonlinear y)

/- Independent Jordan cardinality and distinct HC supports prove exhaustion. -/
include a1 d6 isogeny jordan hp hn hcross in
theorem hcMap_bijective : Function.Bijective (hcMap principal nonlinear E hpE hnE) := by
  classical
  let e := jordanLabels E UA UB UZ a1 d6 isogeny jordan
  letI : Fintype E := Fintype.ofEquiv SeriesLabels e
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, Fintype.card_congr e⟩
  intro x y h
  apply hcCharacter_injective principal nonlinear hp hn hcross
  have he := congrArg Subtype.val h
  rcases x with ⟨a, l | l⟩ <;> rcases y with ⟨b, m | m⟩ <;> exact he

def hcLabels : SeriesLabels ≃ E :=
  Equiv.ofBijective (hcMap principal nonlinear E hpE hnE)
    (hcMap_bijective principal nonlinear E hpE hnE UA UB UZ a1 d6 isogeny jordan hp hn hcross)

theorem hcLabels_principal (a : Fin 2) (l : D6PrincipalLabels) :
    (hcLabels principal nonlinear E hpE hnE UA UB UZ a1 d6 isogeny jordan hp hn hcross
      (a, Sum.inl l)).val = principal (a, l) := rfl

theorem hcLabels_nonlinear (a : Fin 2) (l : B2Labels) :
    (hcLabels principal nonlinear E hpE hnE UA UB UZ a1 d6 isogeny jordan hp hn hcross
      (a, Sum.inr l)).val = nonlinear (a, l) := rfl
end HC
end Feit.E7A1D6OriginalHCLabelsR55
