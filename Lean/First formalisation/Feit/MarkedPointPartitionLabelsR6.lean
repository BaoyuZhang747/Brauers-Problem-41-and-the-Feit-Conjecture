import Feit.FinitePointPartitionLabelsR6
import Feit.YoungDiagramRemovableDominoR6

/-!
The literal marked construction of marked_parabolic.tex18-43. Every point
carrying the chosen diagram is marked. Two outside one-box partitions and
the remaining middle partition reconstruct the original data exactly.
All ranks and stability assertions are derived; the middle rank may be zero.
-/

noncomputable section
open scoped BigOperators Classical
namespace Feit.MarkedPointPartitionLabelsR6
open StaircaseYoungDiagramsR2 YoungDiagramRemovableDominoR6

def oneBox : YoungDiagram := staircase 1

theorem oneBox_card : oneBox.card=1 := by decide

theorem oneBox_ne_bot : oneBox≠⊥ := by
  intro h
  have he := oneBox_card
  rw [h] at he
  contradiction

variable {X : Type*} (P : X → YoungDiagram) (Λ μ : YoungDiagram)

def outside (x : X) : YoungDiagram := if P x=Λ then oneBox else ⊥
def middle (x : X) : YoungDiagram := if P x=Λ then μ else P x

theorem outside_card (x : X) : (outside P Λ x).card=if P x=Λ then 1 else 0 := by
  by_cases h : P x=Λ
  · simp [outside,h,oneBox_card]
  · simp [outside,h,YoungDiagram.card,YoungDiagram.cells_bot]

theorem outside_ne_bot_iff (x : X) : outside P Λ x≠⊥ ↔ P x=Λ := by
  by_cases h : P x=Λ <;> simp only [outside,h,ite_true,ite_false,oneBox_ne_bot,ne_eq,not_false_eq_true,not_true_eq_false]

theorem card_balance (hdom : RemovableDomino Λ μ) (x : X) :
    (P x).card=2*(outside P Λ x).card+(middle P Λ μ x).card := by
  have hd := hdom.card_add_two
  by_cases h : P x=Λ
  · simpa [outside,middle,h,oneBox_card,Nat.add_comm] using hd.symm
  · simp [outside,middle,h,YoungDiagram.card,YoungDiagram.cells_bot]

theorem reconstruct (x : X) :
    P x=if outside P Λ x≠⊥ then Λ else middle P Λ μ x := by
  by_cases h : P x=Λ <;> simp [outside,middle,h,oneBox_ne_bot]

theorem reconstruction_iff (R : X → YoungDiagram) :
    P=R ↔ outside P Λ=outside R Λ ∧ middle P Λ μ=middle R Λ μ := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨ho,hm⟩
    funext x
    rw [reconstruct P Λ μ x,reconstruct R Λ μ x,ho,hm]

theorem outside_comp {Y : Type*} (e : Y → X) : outside (P∘e) Λ=outside P Λ∘e := rfl
theorem middle_comp {Y : Type*} (e : Y → X) : middle (P∘e) Λ μ=middle P Λ μ∘e := rfl

variable [Finite X]
local instance pointFintype : Fintype X := Fintype.ofFinite _

def outsideRank : ℕ := ∑x:X,(outside P Λ x).card
def middleRank : ℕ := ∑x:X,(middle P Λ μ x).card

theorem outsideRank_eq_card : outsideRank P Λ=Nat.card {x:X // P x=Λ} := by
  simp only [outsideRank,outside_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp

theorem outsideRank_pos (hocc : ∃x,P x=Λ) : 0<outsideRank P Λ := by
  rw [outsideRank_eq_card]
  have : Nonempty {x:X // P x=Λ} := by
    obtain ⟨x,hx⟩ := hocc
    exact ⟨⟨x,hx⟩⟩
  exact Nat.card_pos

theorem rank_balance (hdom : RemovableDomino Λ μ) :
    (∑x:X,(P x).card)=2*outsideRank P Λ+middleRank P Λ μ := by
  simp_rw [card_balance P Λ μ hdom]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  rfl

variable (f : Equiv.Perm X) (hP : ∀x,P (f x)=P x)

include hP in
theorem outside_invariant (x : X) : outside P Λ (f x)=outside P Λ x := by
  simp only [outside,hP]

include hP in
theorem middle_invariant (x : X) : middle P Λ μ (f x)=middle P Λ μ x := by
  simp only [middle,hP]

include hP in
theorem outside_square_invariant (x : X) : outside P Λ ((f^2) x)=outside P Λ x := by
  change outside P Λ (f (f x))=outside P Λ x
  rw [outside_invariant P Λ f hP,outside_invariant P Λ f hP]

end Feit.MarkedPointPartitionLabelsR6
