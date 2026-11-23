import Feit.E7D4OriginalSeriesCensusR45

/-! Literal partition-label action of exc:e7-order-four, Step2 and Step3.
The five A3 labels are 4,31,22,211,1111 and the two A1 labels are2,11.
The actual component interchanges the two A3 factors; selected opposition
and field operators fix their partition labels and are separate source
statements. This finite deduction assumes no character count, constituent
packet size, or character action. The original Jordan/source binding is
provided by subsequent callers, not by the finite label enumeration. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderFourOriginalLabelsR46

abbrev A3Label := Fin 5
abbrev A1Label := Fin 2
abbrev SplitLabel := A3Label × A3Label × A1Label
abbrev TwistedLabel := A3Label × A1Label
abbrev PairedIndex := A3Label × A1Label
abbrev UnorderedDistinct := {i : A3Label × A3Label // i.1 < i.2}
abbrev SingleIndex := UnorderedDistinct × A1Label
abbrev PacketIndex := PairedIndex ⊕ SingleIndex

def a3Partition : A3Label → List ℕ
  | 0 => [4]
  | 1 => [3,1]
  | 2 => [2,2]
  | 3 => [2,1,1]
  | 4 => [1,1,1,1]

def a1Partition : A1Label → List ℕ
  | 0 => [2]
  | 1 => [1,1]

def component (i : SplitLabel) : SplitLabel := (i.2.1,i.1,i.2.2)
def pairedLabel (i : PairedIndex) : SplitLabel := (i.1,i.1,i.2)
def singleLabel (i : SingleIndex) : SplitLabel := (i.1.val.1,i.1.val.2,i.2)
def representative : PacketIndex → SplitLabel
  | .inl i => pairedLabel i
  | .inr i => singleLabel i

def packetIndex (i : SplitLabel) : PacketIndex :=
  if heq : (i.1 = i.2.1) then .inl (i.1,i.2.2)
  else if hlt : (i.1 < i.2.1) then .inr (⟨(i.1,i.2.1),hlt⟩,i.2.2)
  else .inr (⟨(i.2.1,i.1),lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)⟩,i.2.2)

theorem component_involutive : Function.Involutive component := fun _ => rfl

theorem packetIndex_representative : ∀ i : PacketIndex,
    packetIndex (representative i) = i := by decide

theorem packetIndex_component : ∀ i : SplitLabel,
    packetIndex (component i) = packetIndex i := by decide

theorem representative_exhausts : ∀ i : SplitLabel,
    i = representative (packetIndex i) ∨ i = component (representative (packetIndex i)) := by decide

theorem paired_fixed : ∀ i : PairedIndex, component (pairedLabel i) = pairedLabel i := by decide

theorem single_moved : ∀ i : SingleIndex, component (singleLabel i) ≠ singleLabel i := by decide

theorem fixed_iff_paired : ∀ i : SplitLabel,
    component i = i ↔ ∃ j, pairedLabel j = i := by decide

theorem representative_orbit_iff (i j : PacketIndex) :
    representative i = representative j ∨ representative i = component (representative j) ↔ i=j := by
  constructor
  · rintro (h | h)
    · simpa only [packetIndex_representative] using congrArg packetIndex h
    · simpa only [packetIndex_component,packetIndex_representative] using congrArg packetIndex h
  · rintro rfl
    exact Or.inl rfl

theorem split_label_card : Fintype.card SplitLabel = 50 := by decide
theorem paired_index_card : Fintype.card PairedIndex = 10 := by decide
theorem single_index_card : Fintype.card SingleIndex = 20 := by decide
theorem twisted_label_card : Fintype.card TwistedLabel = 10 := by decide

end Feit.E7OrderFourOriginalLabelsR46
