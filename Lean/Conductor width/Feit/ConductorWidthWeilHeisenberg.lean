import Feit.ConductorWidthWeilForm

/-! The actual symplectic Heisenberg group on K cubed times the prime field.
Its symmetric multiplication exposes the vector lifts needed for the parity
average in the Weil construction. -/

noncomputable section
open scoped Classical commutatorElement
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary

variable (q : ℕ) [Fact q.Prime]

@[ext] structure Heisenberg where
  vector : Space q
  scalar : ZMod q

def coordinateEquiv : Heisenberg q ≃ Space q × ZMod q where
  toFun a := (a.vector, a.scalar)
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite (Heisenberg q) := Finite.of_equiv _ (coordinateEquiv q).symm

instance : Group (Heisenberg q) where
  one := ⟨0, 0⟩
  mul a b := ⟨a.vector + b.vector, a.scalar + b.scalar + symplectic q a.vector b.vector / 2⟩
  inv a := ⟨-a.vector, -a.scalar⟩
  mul_assoc a b c := by
    apply Heisenberg.ext
    · exact add_assoc _ _ _
    · change (a.scalar + b.scalar + symplectic q a.vector b.vector / 2) + c.scalar +
        symplectic q (a.vector + b.vector) c.vector / 2 =
        a.scalar + (b.scalar + c.scalar + symplectic q b.vector c.vector / 2) +
        symplectic q a.vector (b.vector + c.vector) / 2
      simp only [map_add, LinearMap.add_apply]
      ring
  one_mul a := by
    apply Heisenberg.ext
    · exact zero_add _
    · change 0 + a.scalar + symplectic q 0 a.vector / 2 = a.scalar
      simp
  mul_one a := by
    apply Heisenberg.ext
    · exact add_zero _
    · change a.scalar + 0 + symplectic q a.vector 0 / 2 = a.scalar
      simp
  inv_mul_cancel a := by
    apply Heisenberg.ext
    · exact neg_add_cancel _
    · change -a.scalar + a.scalar + symplectic q (-a.vector) a.vector / 2 = 0
      simp [symplectic_alternating]

@[simp] theorem mul_vector (a b : Heisenberg q) : (a * b).vector = a.vector + b.vector := rfl
@[simp] theorem mul_scalar (a b : Heisenberg q) :
    (a * b).scalar = a.scalar + b.scalar + symplectic q a.vector b.vector / 2 := rfl
@[simp] theorem one_vector : (1 : Heisenberg q).vector = 0 := rfl
@[simp] theorem one_scalar : (1 : Heisenberg q).scalar = 0 := rfl
@[simp] theorem inv_vector (a : Heisenberg q) : a⁻¹.vector = -a.vector := rfl
@[simp] theorem inv_scalar (a : Heisenberg q) : a⁻¹.scalar = -a.scalar := rfl

def lift (v : Space q) : Heisenberg q := ⟨v, 0⟩
def centre : Multiplicative (ZMod q) →* Heisenberg q where
  toFun z := ⟨0, z.toAdd⟩
  map_one' := rfl
  map_mul' z t := by
    apply Heisenberg.ext
    · simp
    · change z.toAdd + t.toAdd = z.toAdd + t.toAdd + symplectic q 0 0 / 2
      simp

def central : Subgroup (Heisenberg q) where
  carrier := {a | a.vector = 0}
  one_mem' := rfl
  mul_mem' ha hb := by
    change _ = 0 at ha hb
    simp [ha, hb]
  inv_mem' ha := by
    change _ = 0 at ha
    simp [ha]

@[simp] theorem mem_central (a : Heisenberg q) : a ∈ central q ↔ a.vector = 0 := Iff.rfl

theorem central_commutes (c : central q) (a : Heisenberg q) : a * c = c * a := by
  have hc : c.val.vector = 0 := c.property
  apply Heisenberg.ext
  · simp [hc]
  · simp [hc, add_comm]

instance : (central q).Normal where
  conj_mem a ha g := by
    change a.vector = 0 at ha
    change (g * a * g⁻¹).vector = 0
    simp [ha]

def centreEquiv : central q ≃* Multiplicative (ZMod q) where
  toFun c := Multiplicative.ofAdd c.val.scalar
  invFun z := ⟨⟨0, z.toAdd⟩, rfl⟩
  left_inv c := by
    apply Subtype.ext
    exact Heisenberg.ext c.property.symm rfl
  right_inv _ := rfl
  map_mul' c d := by
    have hc : c.val.vector = 0 := c.property
    apply Multiplicative.toAdd.injective
    change c.val.scalar + d.val.scalar + symplectic q c.val.vector d.val.vector / 2 = _
    simp [hc]

theorem lift_mul (v w : Space q) : lift q v * lift q w =
    centre q (Multiplicative.ofAdd (symplectic q v w / 2)) * lift q (v + w) := by
  apply Heisenberg.ext <;> simp [lift, centre]

theorem commutator_formula (hq : Admissible q) (a b : Heisenberg q) :
    ⁅a, b⁆ = centre q (Multiplicative.ofAdd (symplectic q a.vector b.vector)) := by
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    apply two_ne_zero q hq
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap (ZMod q) (QuadraticField q)) h
  apply Heisenberg.ext
  · simp [commutatorElement_def, centre]
  · simp only [commutatorElement_def, mul_scalar, mul_vector, inv_vector, inv_scalar,
      map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, symplectic_alternating,
      centre, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [symplectic_neg_swap q b.vector a.vector]
    field_simp
    ring

theorem commutator_mem (a b : Heisenberg q) : ⁅a, b⁆ ∈ central q := by
  change (a * b * a⁻¹ * b⁻¹).vector = 0
  simp

theorem card_heisenberg : Nat.card (Heisenberg q) = q ^ 7 := by
  rw [Nat.card_congr (coordinateEquiv q), Nat.card_prod, space_card]
  simp
  ring

theorem card_central : Nat.card (central q) = q := by
  rw [Nat.card_congr (centreEquiv q).toEquiv]
  rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod q) ≃ ZMod q)]
  simp

theorem central_index : (central q).index = q ^ 6 := by
  have h := (central q).card_mul_index
  rw [card_central, card_heisenberg] at h
  have hq : 0 < q := (Fact.out : q.Prime).pos
  apply Nat.eq_of_mul_eq_mul_left hq
  simpa only [← pow_succ', show 6 + 1 = 7 by decide] using h

end Feit.ConductorWidthWeil
