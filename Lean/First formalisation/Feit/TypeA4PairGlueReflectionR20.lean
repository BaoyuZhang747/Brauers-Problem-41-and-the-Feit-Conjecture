import Feit.TypeA4PairGlueFormR20

/-! Norm-two reflections on the actual glued A4 pair. The integer coefficient
is obtained from the proved integrality of the original form. Closure,
involution and isometry are conclusions, not lattice-model assumptions. -/
noncomputable section
namespace Feit.TypeA4PairGlueReflectionR20
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20

def formHom (x : glued) : glued →+ ℚ where
  toFun y := pairForm x.val y.val
  map_zero' := by simp [pairForm]
  map_add' y z := by
    change pairForm x.val (y.val + z.val) =
      pairForm x.val y.val + pairForm x.val z.val
    rw [pairForm_symmetric x.val, pairForm_add_left,
      pairForm_symmetric y.val, pairForm_symmetric z.val]

theorem formHom_apply (x y : glued) :
    formHom x y = pairForm x.val y.val := rfl

theorem formHom_symmetric (x y : glued) : formHom x y = formHom y x :=
  pairForm_symmetric x.val y.val

def integerPairing (x y : glued) : ℤ := Classical.choose (glued_integral x y)

theorem integerPairing_cast (x y : glued) :
    (integerPairing x y : ℚ) = formHom x y :=
  (Classical.choose_spec (glued_integral x y)).symm

def pairingHom (x : glued) : glued →+ ℤ where
  toFun := integerPairing x
  map_zero' := by
    apply Int.cast_injective (α := ℚ)
    rw [integerPairing_cast, map_zero, Int.cast_zero]
  map_add' y z := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add, integerPairing_cast, integerPairing_cast, integerPairing_cast]
    exact (formHom x).map_add y z

theorem pairingHom_cast (x y : glued) :
    (pairingHom x y : ℚ) = formHom x y := integerPairing_cast x y

theorem pairingHom_symmetric (x y : glued) : pairingHom x y = pairingHom y x := by
  apply Int.cast_injective (α := ℚ)
  rw [pairingHom_cast, pairingHom_cast]
  exact formHom_symmetric x y

theorem pairingHom_self (x : glued) (hx : pairForm x.val x.val = 2) :
    pairingHom x x = 2 := by
  apply Int.cast_injective (α := ℚ)
  rw [pairingHom_cast]
  exact hx

def reflection (x y : glued) : glued := y - pairingHom x y • x

theorem reflection_val (x y : glued) :
    (reflection x y).val = y.val - pairingHom x y • x.val := rfl

theorem reflection_mem (x y : glued) :
    y.val - pairingHom x y • x.val ∈ glued := (reflection x y).property

theorem reflection_add (x y z : glued) :
    reflection x (y + z) = reflection x y + reflection x z := by
  simp only [reflection, map_add, add_zsmul]
  abel

theorem pairingHom_reflection (x y : glued) (hx : pairForm x.val x.val = 2) :
    pairingHom x (reflection x y) = -pairingHom x y := by
  rw [reflection, map_sub, map_zsmul, pairingHom_self x hx]
  simp only [zsmul_eq_mul]
  change pairingHom x y - pairingHom x y * 2 = -pairingHom x y
  ring

theorem reflection_involutive (x : glued) (hx : pairForm x.val x.val = 2) :
    Function.Involutive (reflection x) := by
  intro y
  change reflection x y - pairingHom x (reflection x y) • x = y
  rw [pairingHom_reflection x y hx]
  simp only [reflection, neg_smul, sub_neg_eq_add]
  exact sub_add_cancel y (pairingHom x y • x)

def reflectionEquiv (x : glued) (hx : pairForm x.val x.val = 2) : glued ≃+ glued where
  toFun := reflection x
  invFun := reflection x
  left_inv := reflection_involutive x hx
  right_inv := reflection_involutive x hx
  map_add' := reflection_add x

theorem reflectionEquiv_apply (x y : glued) (hx : pairForm x.val x.val = 2) :
    reflectionEquiv x hx y = y - pairingHom x y • x := rfl

theorem reflection_isometry (x y z : glued) (hx : pairForm x.val x.val = 2) :
    pairForm (reflection x y).val (reflection x z).val = pairForm y.val z.val := by
  change formHom (reflection x y) (reflection x z) = formHom y z
  calc
    _ = formHom z (reflection x y) -
        (pairingHom x z : ℚ) * formHom x (reflection x y) := by
      change formHom (reflection x y) (z - pairingHom x z • x) = _
      rw [map_sub, map_zsmul]
      rw [formHom_symmetric (reflection x y) z, formHom_symmetric (reflection x y) x]
      simp only [zsmul_eq_mul]
    _ = (formHom z y - (pairingHom x y : ℚ) * formHom z x) -
        (pairingHom x z : ℚ) *
          (formHom x y - (pairingHom x y : ℚ) * formHom x x) := by
      simp only [reflection, map_sub, map_zsmul, zsmul_eq_mul]
    _ = formHom y z := by
      rw [formHom_symmetric z y, formHom_symmetric z x]
      have hxx : formHom x x = 2 := hx
      rw [hxx, ← pairingHom_cast x y, ← pairingHom_cast x z]
      ring

theorem reflection_self (x : glued) (hx : pairForm x.val x.val = 2) :
    reflection x x = -x := by
  rw [reflection, pairingHom_self x hx]
  simp only [show (2 : ℤ) = 1 + 1 from rfl, add_zsmul, one_zsmul]
  abel

end Feit.TypeA4PairGlueReflectionR20
