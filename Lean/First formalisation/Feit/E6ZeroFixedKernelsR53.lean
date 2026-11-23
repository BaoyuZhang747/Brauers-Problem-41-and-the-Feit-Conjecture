import Feit.E6TwistedAntiLabelsR52

/-! Literal finite kernels used in the central-trivial E6 rational-form calculation.
The original isogeny kernels and Frobenius actions must separately be identified
with these coordinate models. No cokernel or algebraic-group identification is
assumed or concluded in this file. -/

set_option Elab.async false
namespace Feit.E6ZeroFixedKernelsR53

abbrev Tri3 := ZMod 3 × (ZMod 3 × ZMod 3)
def Plane (x : Tri3) : Prop := x.1 + x.2.1 + x.2.2 = 0
def swap3 (x : Tri3) : Tri3 := (x.1, x.2.2, x.2.1)
def negSwap3 (x : Tri3) : Tri3 := (-x.1, -x.2.2, -x.2.1)
instance (x : Tri3) : Decidable (Plane x) :=
  inferInstanceAs (Decidable (x.1 + x.2.1 + x.2.2 = 0))

theorem plane_coordinates :
    ∀ x : Tri3, Plane x ↔ ∃ a b : ZMod 3, x = (-a-b, a, b) := by decide
theorem plane_swap_coordinates :
    ∀ x : Tri3, (Plane x ∧ swap3 x = x) ↔
      ∃ a : ZMod 3, x = (a,a,a) := by decide
theorem plane_neg_swap_coordinates :
    ∀ x : Tri3, (Plane x ∧ negSwap3 x = x) ↔
      ∃ a : ZMod 3, x = (0,a,-a) := by decide
theorem plane_card : Fintype.card {x : Tri3 // Plane x} = 9 := by decide
theorem plane_swap_fixed_card :
    Fintype.card {x : Tri3 // Plane x ∧ swap3 x = x} = 3 := by decide
theorem plane_neg_swap_fixed_card :
    Fintype.card {x : Tri3 // Plane x ∧ negSwap3 x = x} = 3 := by decide

abbrev Pair2 := ZMod 2 × ZMod 2
def swap2 (x : Pair2) : Pair2 := (x.2,x.1)
theorem pair_coordinates :
    ∀ x : Pair2, swap2 x = x ↔ ∃ a : ZMod 2, x = (a,a) := by decide
theorem pair_card : Fintype.card Pair2 = 4 := by decide
theorem pair_swap_fixed_card :
    Fintype.card {x : Pair2 // swap2 x = x} = 2 := by decide

abbrev Quad2 := ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2))
def EvenPlane (x : Quad2) : Prop := x.1+x.2.1+x.2.2.1+x.2.2.2 = 0
def swap4 (x : Quad2) : Quad2 := (x.2.1,x.1,x.2.2.1,x.2.2.2)
instance (x : Quad2) : Decidable (EvenPlane x) :=
  inferInstanceAs (Decidable (x.1+x.2.1+x.2.2.1+x.2.2.2 = 0))
theorem even_plane_coordinates :
    ∀ x : Quad2, EvenPlane x ↔
      ∃ a b c : ZMod 2, x = (a,b,c,a+b+c) := by decide
theorem even_plane_swap_coordinates :
    ∀ x : Quad2, (EvenPlane x ∧ swap4 x = x) ↔
      ∃ a b : ZMod 2, x = (a,a,b,b) := by decide
theorem even_plane_card : Fintype.card {x : Quad2 // EvenPlane x} = 8 := by decide
theorem even_plane_swap_fixed_card :
    Fintype.card {x : Quad2 // EvenPlane x ∧ swap4 x = x} = 4 := by decide

/- The faithful rational forms use the three-cycle on the same finite kernels. -/
def rot3 (x : Tri3) : Tri3 := (x.2.1,x.2.2,x.1)
theorem plane_rotation_coordinates :
    ∀ x : Tri3, (Plane x ∧ rot3 x = x) ↔
      ∃ a : ZMod 3, x = (a,a,a) := by decide
theorem plane_rotation_fixed_card :
    Fintype.card {x : Tri3 // Plane x ∧ rot3 x = x} = 3 := by decide

abbrev Tri2 := ZMod 2 × (ZMod 2 × ZMod 2)
def SmallEvenPlane (x : Tri2) : Prop := x.1+x.2.1+x.2.2 = 0
def rot2 (x : Tri2) : Tri2 := (x.2.1,x.2.2,x.1)
instance (x : Tri2) : Decidable (SmallEvenPlane x) :=
  inferInstanceAs (Decidable (x.1+x.2.1+x.2.2 = 0))
theorem small_even_plane_coordinates :
    ∀ x : Tri2, SmallEvenPlane x ↔
      ∃ a b : ZMod 2, x = (a,b,a+b) := by decide
theorem small_even_plane_card :
    Fintype.card {x : Tri2 // SmallEvenPlane x} = 4 := by decide
theorem small_even_rotation_coordinates :
    ∀ x : Tri2, (SmallEvenPlane x ∧ rot2 x = x) ↔ x = (0,0,0) := by decide
theorem small_even_rotation_fixed_card :
    Fintype.card {x : Tri2 // SmallEvenPlane x ∧ rot2 x = x} = 1 := by decide

def rot4 (x : Quad2) : Quad2 := (x.2.1,x.2.2.1,x.1,x.2.2.2)
theorem even_plane_rotation_coordinates :
    ∀ x : Quad2, (EvenPlane x ∧ rot4 x = x) ↔
      ∃ a : ZMod 2, x = (a,a,a,a) := by decide
theorem even_plane_rotation_fixed_card :
    Fintype.card {x : Quad2 // EvenPlane x ∧ rot4 x = x} = 2 := by decide

end Feit.E6ZeroFixedKernelsR53
