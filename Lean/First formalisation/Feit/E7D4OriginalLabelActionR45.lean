import Feit.E7A7OriginalSeriesR44

/-! The literal finite label action used in the D4-toral E7 argument.
The ten fixed split D4 labels are the nine nondegenerate unordered
bipartitions displayed in e7_d4_toral plus its unique cuspidal label.
The remaining four labels are two degenerate pairs; graph opposition swaps
the two labels in each pair. The actual Jordan/source identification with
these labels is separate and must use GM 4.4.2--14,28--30 and 4.5.11(a).
No character count or character action is assumed in this finite deduction. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7D4OriginalLabelActionR45

abbrev SplitD4 := Fin 10 ⊕ (Fin 2 × Bool)
abbrev SplitLabel := SplitD4 × Bool × Bool
abbrev TwistedLabel := Fin 10 × Bool

def graph : SplitD4 → SplitD4
  | .inl i => .inl i
  | .inr (i, b) => .inr (i, !b)

def component (i : SplitLabel) : SplitLabel := (graph i.1, i.2.2, i.2.1)

theorem graph_involutive : Function.Involutive graph := by
  intro i
  rcases i with i | ⟨i,b⟩
  · rfl
  · cases b <;> rfl

theorem component_involutive : Function.Involutive component := by
  rintro ⟨i,x,y⟩
  change (graph (graph i), x, y) = (i, x, y)
  rw [graph_involutive i]

def pairedLabel (i : Fin 10 × Bool) : SplitLabel := (.inl i.1, i.2, i.2)

/-- Ten orbits swap the A1 labels with fixed D4 label; eight use one
chosen label in each degenerate D4 pair and arbitrary A1 labels. -/
abbrev SingleIndex := Fin 10 ⊕ (Fin 2 × Bool × Bool)

def singleLabel : SingleIndex → SplitLabel
  | .inl i => (.inl i, false, true)
  | .inr (i,x,y) => (.inr (i,false), x, y)

abbrev PacketIndex := (Fin 10 × Bool) ⊕ SingleIndex

def representative : PacketIndex → SplitLabel
  | .inl i => pairedLabel i
  | .inr i => singleLabel i

def packetIndex : SplitLabel → PacketIndex
  | (.inl i, false, false) => .inl (i,false)
  | (.inl i, true, true) => .inl (i,true)
  | (.inl i, false, true) => .inr (.inl i)
  | (.inl i, true, false) => .inr (.inl i)
  | (.inr (i,false), x,y) => .inr (.inr (i,x,y))
  | (.inr (i,true), x,y) => .inr (.inr (i,y,x))

theorem packetIndex_representative (i : PacketIndex) :
    packetIndex (representative i) = i := by
  rcases i with ⟨i,b⟩ | (i | ⟨i,x,y⟩)
  · cases b <;> rfl
  · rfl
  · rfl

theorem packetIndex_component (i : SplitLabel) : packetIndex (component i) = packetIndex i := by
  rcases i with ⟨i,x,y⟩
  rcases i with i | ⟨i,b⟩
  · cases x <;> cases y <;> rfl
  · cases b <;> rfl

theorem representative_exhausts (i : SplitLabel) :
    i = representative (packetIndex i) ∨ i = component (representative (packetIndex i)) := by
  rcases i with ⟨i,x,y⟩
  rcases i with i | ⟨i,b⟩
  · cases x <;> cases y <;> simp [packetIndex, representative, pairedLabel, singleLabel, component, graph]
  · cases b <;> simp [packetIndex, representative, singleLabel, component, graph]

theorem representative_orbit_iff (i j : PacketIndex) :
    representative i = representative j ∨ representative i = component (representative j) ↔ i = j := by
  constructor
  · intro h
    rcases h with h | h
    · simpa only [packetIndex_representative] using congrArg packetIndex h
    · simpa only [packetIndex_component, packetIndex_representative] using congrArg packetIndex h
  · rintro rfl
    exact Or.inl rfl

theorem paired_fixed (i : Fin 10 × Bool) : component (pairedLabel i) = pairedLabel i := rfl

theorem single_moved (i : SingleIndex) : component (singleLabel i) ≠ singleLabel i := by
  rcases i with i | ⟨i,x,y⟩
  · simp [component, singleLabel, graph]
  · simp [component, singleLabel, graph]

theorem fixed_iff_paired (i : SplitLabel) :
    component i = i ↔ ∃ j, pairedLabel j = i := by
  constructor
  · intro h
    rcases i with ⟨i,x,y⟩
    rcases i with i | ⟨i,b⟩
    · have hxy : y = x := congrArg (fun a : SplitLabel => a.2.1) h
      subst y
      exact ⟨(i,x), rfl⟩
    · cases b <;> simp [component, graph] at h
  · rintro ⟨j,rfl⟩
    exact paired_fixed j

theorem split_label_card : Fintype.card SplitLabel = 56 := by decide
theorem paired_index_card : Fintype.card (Fin 10 × Bool) = 20 := by decide
theorem single_index_card : Fintype.card SingleIndex = 18 := by decide
theorem twisted_label_card : Fintype.card TwistedLabel = 20 := by decide

end Feit.E7D4OriginalLabelActionR45
