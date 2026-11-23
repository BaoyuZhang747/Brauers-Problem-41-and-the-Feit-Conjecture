import Feit.E7D4OriginalSeriesCensusR45

/-! Literal order-six A2 partition labels of the updated manuscript.
Factor-fixed labels are (lambda,nu,mu), with the component swapping the
outer factors lambda and mu. The factor-swapped form has two A2 labels.
The rational-lift sign is not assigned by these names: it switches with
q modulo twelve. No character count or restriction packet is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderSixOriginalLabelsR48

abbrev A2Label := Fin 3
abbrev MiddleLabel := Fin 3
abbrev FactorFixedLabel := A2Label × A2Label × MiddleLabel
abbrev FactorSwappedLabel := A2Label × MiddleLabel
abbrev PairedIndex := A2Label × MiddleLabel
abbrev UnorderedDistinct := {i : A2Label × A2Label // i.1 < i.2}
abbrev SingleIndex := UnorderedDistinct × MiddleLabel
abbrev PacketIndex := PairedIndex ⊕ SingleIndex

def a2Partition : A2Label → List ℕ
  | 0 => [3]
  | 1 => [2,1]
  | 2 => [1,1,1]

def component (i : FactorFixedLabel) : FactorFixedLabel := (i.2.2,i.2.1,i.1)
def pairedLabel (i : PairedIndex) : FactorFixedLabel := (i.1,i.2,i.1)
def singleLabel (i : SingleIndex) : FactorFixedLabel := (i.1.val.1,i.2,i.1.val.2)
def representative : PacketIndex → FactorFixedLabel
  | .inl i => pairedLabel i
  | .inr i => singleLabel i

def packetIndex (i : FactorFixedLabel) : PacketIndex :=
  if heq : (i.1 = i.2.2) then .inl (i.1,i.2.1)
  else if hlt : (i.1 < i.2.2) then .inr (⟨(i.1,i.2.2),hlt⟩,i.2.1)
  else .inr (⟨(i.2.2,i.1),lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)⟩,i.2.1)

theorem component_involutive : Function.Involutive component := fun _ => rfl

theorem packetIndex_representative : ∀ i : PacketIndex,
    packetIndex (representative i) = i := by decide

theorem packetIndex_component : ∀ i : FactorFixedLabel,
    packetIndex (component i) = packetIndex i := by decide

theorem representative_exhausts : ∀ i : FactorFixedLabel,
    i = representative (packetIndex i) ∨ i = component (representative (packetIndex i)) := by decide

theorem paired_fixed : ∀ i : PairedIndex, component (pairedLabel i) = pairedLabel i := by decide

theorem single_moved : ∀ i : SingleIndex, component (singleLabel i) ≠ singleLabel i := by decide

theorem fixed_iff_paired : ∀ i : FactorFixedLabel,
    component i = i ↔ ∃ j, pairedLabel j = i := by decide

theorem representative_orbit_iff (i j : PacketIndex) :
    representative i = representative j ∨ representative i = component (representative j) ↔ i=j := by
  constructor
  · rintro (h | h)
    · simpa only [packetIndex_representative] using congrArg packetIndex h
    · simpa only [packetIndex_component,packetIndex_representative] using congrArg packetIndex h
  · rintro rfl
    exact Or.inl rfl

theorem factor_fixed_label_card : Fintype.card FactorFixedLabel = 27 := by decide
theorem paired_index_card : Fintype.card PairedIndex = 9 := by decide
theorem single_index_card : Fintype.card SingleIndex = 9 := by decide
theorem factor_swapped_label_card : Fintype.card FactorSwappedLabel = 9 := by decide

end Feit.E7OrderSixOriginalLabelsR48
