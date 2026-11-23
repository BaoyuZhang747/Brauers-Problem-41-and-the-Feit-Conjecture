import Feit.E6TwistedAntiLabelsR52

/-! Literal cyclic factor-label arithmetic in the central-trivial E6 series.
The finite labels below are not identified with original characters by this file.
That identification and the three extensions of an invariant label require the
separately stated Jordan/Clifford source and original application. -/

set_option Elab.async false
namespace Feit.E6ZeroCyclicLabelsR53

abbrev Triple (n : Nat) := Fin n × (Fin n × Fin n)

def rot {n : Nat} (x : Triple n) : Triple n := (x.2.1, x.2.2, x.1)
def flip {n : Nat} (x : Triple n) : Triple n := (x.1, x.2.2, x.2.1)
def code {n : Nat} (x : Triple n) : Nat := n*n*x.1.val+n*x.2.1.val+x.2.2.val
def SameOrbit {n : Nat} (x y : Triple n) : Prop :=
  x = y ∨ x = rot y ∨ x = rot (rot y)
def Fixed {n : Nat} (x : Triple n) : Prop := rot x = x
def FreeRep {n : Nat} (x : Triple n) : Prop :=
  code x < code (rot x) ∧ code x < code (rot (rot x))
def Repeated {n : Nat} (x : Triple n) : Prop :=
  x.1 = x.2.1 ∨ x.1 = x.2.2 ∨ x.2.1 = x.2.2

instance {n : Nat} (x y : Triple n) : Decidable (SameOrbit x y) :=
  inferInstanceAs (Decidable (x = y ∨ x = rot y ∨ x = rot (rot y)))
instance {n : Nat} (x : Triple n) : Decidable (Fixed x) :=
  inferInstanceAs (Decidable (rot x = x))
instance {n : Nat} (x : Triple n) : Decidable (FreeRep x) :=
  inferInstanceAs (Decidable (code x < code (rot x) ∧ code x < code (rot (rot x))))
instance {n : Nat} (x : Triple n) : Decidable (Repeated x) :=
  inferInstanceAs (Decidable (x.1 = x.2.1 ∨ x.1 = x.2.2 ∨ x.2.1 = x.2.2))

theorem rot_cube {n : Nat} (x : Triple n) : rot (rot (rot x)) = x := rfl
theorem flip_square {n : Nat} (x : Triple n) : flip (flip x) = x := rfl
theorem flip_rot {n : Nat} (x : Triple n) : flip (rot x) = rot (rot (flip x)) := rfl

theorem ternary_fixed_iff (x : Triple 3) :
    Fixed x ↔ x.1 = x.2.1 ∧ x.2.1 = x.2.2 := by
  have h : ∀ y : Triple 3, Fixed y ↔ y.1 = y.2.1 ∧ y.2.1 = y.2.2 := by decide
  exact h x

theorem ternary_orbit_partition :
    ∀ x : Triple 3, Fixed x ∨ ∃ y : Triple 3, FreeRep y ∧ SameOrbit x y := by decide

theorem ternary_free_rep_unique :
    ∀ x y : Triple 3, FreeRep x → FreeRep y → SameOrbit x y → x = y := by decide

theorem ternary_fixed_card : Fintype.card {x : Triple 3 // Fixed x} = 3 := by decide
theorem ternary_moved_card : Fintype.card {x : Triple 3 // ¬Fixed x} = 24 := by decide
theorem ternary_free_orbits_card : Fintype.card {x : Triple 3 // FreeRep x} = 8 := by decide
theorem ternary_repeated_free_card :
    Fintype.card {x : Triple 3 // FreeRep x ∧ Repeated x} = 6 := by decide
theorem ternary_distinct_free_card :
    Fintype.card {x : Triple 3 // FreeRep x ∧ ¬Repeated x} = 2 := by decide

theorem distinct_representatives :
    ∀ x : Triple 3, (FreeRep x ∧ ¬Repeated x) ↔
      x = (0,1,2) ∨ x = (0,2,1) := by decide
theorem orientation_orbits_distinct :
    ¬ SameOrbit ((0,1,2) : Triple 3) (0,2,1) := by decide
theorem orientation_flip : flip ((0,1,2) : Triple 3) = (0,2,1) := rfl

theorem binary_orbit_partition :
    ∀ x : Triple 2, Fixed x ∨ ∃ y : Triple 2, FreeRep y ∧ SameOrbit x y := by decide
theorem binary_free_rep_unique :
    ∀ x y : Triple 2, FreeRep x → FreeRep y → SameOrbit x y → x = y := by decide
theorem binary_fixed_card : Fintype.card {x : Triple 2 // Fixed x} = 2 := by decide
theorem binary_free_orbits_card : Fintype.card {x : Triple 2 // FreeRep x} = 2 := by decide

/-- Extension slots above fixed labels, one slot above each free cyclic orbit. -/
abbrev TernaryExtensionSlots := ({x : Triple 3 // Fixed x} × Fin 3) ⊕
  {x : Triple 3 // FreeRep x}
abbrev BinaryExtensionSlots := (({x : Triple 2 // Fixed x} × Fin 3) ⊕
  {x : Triple 2 // FreeRep x}) × Fin 2

theorem ternary_extension_slots_card : Fintype.card TernaryExtensionSlots = 17 := by
  simp only [TernaryExtensionSlots, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, ternary_fixed_card, ternary_free_orbits_card]
theorem binary_extension_slots_card : Fintype.card BinaryExtensionSlots = 16 := by
  simp only [BinaryExtensionSlots, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, binary_fixed_card, binary_free_orbits_card]

end Feit.E6ZeroCyclicLabelsR53
