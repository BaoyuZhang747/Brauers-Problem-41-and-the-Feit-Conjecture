import Feit.FiniteHeisenbergCharacterR2
import Feit.FiniteAdditiveCharacterFieldR2
import Mathlib.GroupTheory.Index

/-! Explicit three-coordinate Heisenberg group for the rank-three local
character calculation. Its SU3 matrix embedding is a separate step. -/

noncomputable section
open scoped Classical commutatorElement
namespace Feit.ConductorWidthUnitaryHeisenberg

@[ext] structure Heis (F : Type*) where
  x : F
  y : F
  z : F
  deriving Fintype, DecidableEq

variable {F : Type*} [CommRing F]

instance : Group (Heis F) where
  one := ⟨0, 0, 0⟩
  mul a b := ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩
  inv a := ⟨-a.x, -a.y, -a.z + a.x * a.y⟩
  mul_assoc a b c := by
    apply Heis.ext
    · change (a.x + b.x) + c.x = a.x + (b.x + c.x)
      ring
    · change (a.y + b.y) + c.y = a.y + (b.y + c.y)
      ring
    · change (a.z + b.z + a.x * b.y) + c.z + (a.x + b.x) * c.y =
        a.z + (b.z + c.z + b.x * c.y) + a.x * (b.y + c.y)
      ring
  one_mul a := by
    apply Heis.ext
    · change 0 + a.x = a.x
      ring
    · change 0 + a.y = a.y
      ring
    · change 0 + a.z + 0 * a.y = a.z
      ring
  mul_one a := by
    apply Heis.ext
    · change a.x + 0 = a.x
      ring
    · change a.y + 0 = a.y
      ring
    · change a.z + 0 + a.x * 0 = a.z
      ring
  inv_mul_cancel a := by
    apply Heis.ext
    · change -a.x + a.x = 0
      ring
    · change -a.y + a.y = 0
      ring
    · change (-a.z + a.x * a.y) + a.z + (-a.x) * a.y = 0
      ring

@[simp] theorem mul_x (a b : Heis F) : (a * b).x = a.x + b.x := rfl
@[simp] theorem mul_y (a b : Heis F) : (a * b).y = a.y + b.y := rfl
@[simp] theorem mul_z (a b : Heis F) : (a * b).z = a.z + b.z + a.x * b.y := rfl
@[simp] theorem one_x : (1 : Heis F).x = 0 := rfl
@[simp] theorem one_y : (1 : Heis F).y = 0 := rfl
@[simp] theorem one_z : (1 : Heis F).z = 0 := rfl
@[simp] theorem inv_x (a : Heis F) : a⁻¹.x = -a.x := rfl
@[simp] theorem inv_y (a : Heis F) : a⁻¹.y = -a.y := rfl
@[simp] theorem inv_z (a : Heis F) : a⁻¹.z = -a.z + a.x * a.y := rfl

def central : Subgroup (Heis F) where
  carrier := {a | a.x = 0 ∧ a.y = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  inv_mem' ha := ⟨by simp [ha.1], by simp [ha.2]⟩

@[simp] theorem mem_central (a : Heis F) : a ∈ central ↔ a.x = 0 ∧ a.y = 0 := Iff.rfl

theorem central_commutes (c : central (F := F)) (a : Heis F) : a * c = c * a := by
  ext <;> simp [c.property.1, c.property.2] <;> ring

instance central_normal : (central (F := F)).Normal where
  conj_mem a ha g := by
    change (g * a * g⁻¹).x = 0 ∧ (g * a * g⁻¹).y = 0
    simp [ha.1, ha.2]

def centerEquiv : central (F := F) ≃* Multiplicative F where
  toFun c := Multiplicative.ofAdd c.val.z
  invFun z := ⟨⟨0, 0, z.toAdd⟩, rfl, rfl⟩
  left_inv c := by
    apply Subtype.ext
    ext <;> simp [c.property.1, c.property.2]
  right_inv z := rfl
  map_mul' c d := by
    apply Multiplicative.toAdd.injective
    change c.val.z + d.val.z + c.val.x * d.val.y = c.val.z + d.val.z
    simp [c.property.1]

theorem commutator_formula (a b : Heis F) :
    ⁅a, b⁆ = ⟨0, 0, a.x * b.y - b.x * a.y⟩ := by
  ext <;> simp [commutatorElement_def] <;> ring

theorem commutator_mem (a b : Heis F) : ⁅a, b⁆ ∈ central (F := F) := by
  rw [commutator_formula]
  exact ⟨rfl, rfl⟩

def coordinatesEquiv : Heis F ≃ F × F × F where
  toFun a := (a.x, a.y, a.z)
  invFun a := ⟨a.1, a.2.1, a.2.2⟩
  left_inv a := by cases a; rfl
  right_inv a := by rcases a with ⟨x, y, z⟩; rfl

variable (q : ℕ) [Fact q.Prime]
abbrev H := Heis (ZMod q)
abbrev C := central (F := ZMod q)

theorem card_H : Nat.card (H q) = q ^ 3 := by
  rw [Nat.card_congr (coordinatesEquiv (F := ZMod q))]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
  ring

theorem card_C : Nat.card (C q) = q := by
  rw [Nat.card_congr (centerEquiv (F := ZMod q)).toEquiv]
  rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod q) ≃ ZMod q)]
  simp

theorem central_index : (C q).index = q ^ 2 := by
  have he := (C q).card_mul_index
  rw [card_C, card_H] at he
  have hq : 0 < q := (Fact.out : q.Prime).pos
  nlinarith

end Feit.ConductorWidthUnitaryHeisenberg
