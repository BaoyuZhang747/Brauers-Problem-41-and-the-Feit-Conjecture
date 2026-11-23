import Feit.E7D4OriginalSeriesCensusR45
import Mathlib.Logic.Equiv.Set

/-! Original mixed B3 census from the literal component action.
The split component SWAPS the two rank-one labels: two fixed packets have
two constituents each and the mixed orbit has one. The folded form has
two fixed labels with two constituents each. No nine-character count or
downstairs family injection is a raw input. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.B3MixedOriginalCensusR51
open E7D4OriginalSeriesCensusR45

def splitSwap (i : Bool × Bool) : Bool × Bool := (i.2, i.1)
def splitRep (r : Fin 3) : Bool × Bool :=
  if r = 0 then (false, false) else if r = 1 then (true, true) else (false, true)
def splitIndex : Bool × Bool → Fin 3
  | (false, false) => 0
  | (true, true) => 1
  | _ => 2

theorem splitSwap_involutive : Function.Involutive splitSwap := by rintro ⟨i,j⟩; rfl
theorem splitIndex_rep (r : Fin 3) : splitIndex (splitRep r) = r := by
  fin_cases r <;> decide
theorem splitIndex_swap (i : Bool × Bool) : splitIndex (splitSwap i) = splitIndex i := by
  rcases i with ⟨i,j⟩; cases i <;> cases j <;> rfl
theorem splitRep_exhausts (i : Bool × Bool) :
    i = splitRep (splitIndex i) ∨ i = splitSwap (splitRep (splitIndex i)) := by
  rcases i with ⟨i,j⟩; cases i <;> cases j <;> decide

theorem original_split_five (P : ComponentSource (Bool × Bool) splitSwap) :
    Nat.card P.EN = 5 ∧
      (∀ b : Bool, Nat.card (P.Packet (b,b)) = 2) ∧
      Nat.card (P.Packet (false,true)) = 1 := by
  classical
  have hp (r : Fin 3) : Nat.card (P.Packet (splitRep r)) = if r = 2 then 1 else 2 := by
    rw [P.packet_card splitSwap_involutive]
    fin_cases r <;> simp [splitSwap, splitRep, Fin.ext_iff]
  letI (r : Fin 3) : Finite (P.Packet (splitRep r)) :=
    Nat.finite_of_card_ne_zero (by rw [hp]; split <;> decide)
  have hcount : Nat.card (Σ r : Fin 3, P.Packet (splitRep r)) = 5 := by
    rw [Nat.card_sigma]
    simp [hp, Fin.sum_univ_three, Fin.ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact (Nat.card_congr (P.seriesEquiv splitSwap_involutive splitRep splitIndex
      splitIndex_rep splitIndex_swap splitRep_exhausts)).symm.trans hcount
  · intro b
    rw [P.packet_card splitSwap_involutive]
    exact if_pos rfl
  · rw [P.packet_card splitSwap_involutive]
    simp [splitSwap]

theorem original_folded_four (P : ComponentSource Bool id) :
    Nat.card P.EN = 4 ∧ ∀ b : Bool, Nat.card (P.Packet b) = 2 := by
  classical
  have htau : Function.Involutive (id : Bool → Bool) := fun _ => rfl
  have hp (b : Bool) : Nat.card (P.Packet b) = 2 := by
    rw [P.packet_card htau]
    exact if_pos rfl
  letI (b : Bool) : Finite (P.Packet b) := Nat.finite_of_card_ne_zero (by rw [hp]; decide)
  have hcount : Nat.card (Σ b : Bool, P.Packet b) = 4 := by
    rw [Nat.card_sigma]
    simp [hp]
  exact ⟨(Nat.card_congr (P.seriesEquiv htau id id (fun _ => rfl) (fun _ => rfl)
    (fun _ => Or.inl rfl))).symm.trans hcount, hp⟩

theorem original_two_series_nine (P : ComponentSource (Bool × Bool) splitSwap)
    (Q : ComponentSource Bool id) {X : Type} (Eplus Eminus : Set X)
    (ep : P.EN ≃ Eplus) (em : Q.EN ≃ Eminus) (hdis : Disjoint Eplus Eminus) :
    Nat.card (Eplus ∪ Eminus : Set X) = 9 := by
  classical
  have hp : Nat.card P.EN = 5 := (original_split_five P).1
  have hm : Nat.card Q.EN = 4 := (original_folded_four Q).1
  letI : Finite P.EN := Nat.finite_of_card_ne_zero (by rw [hp]; decide)
  letI : Finite Q.EN := Nat.finite_of_card_ne_zero (by rw [hm]; decide)
  have he : (Eplus ∪ Eminus : Set X) ≃ P.EN ⊕ Q.EN :=
    (Equiv.Set.union hdis).trans (Equiv.sumCongr ep.symm em.symm)
  rw [Nat.card_congr he, Nat.card_sum, hp, hm]

end Feit.B3MixedOriginalCensusR51
