import Feit.RationalLatticeOperatorsR8

/-! The literal extension of an integer pairing to Q tensor Z X and
Q tensor Z Y. Integral evaluation and adjointness are proved on these
actual tensor spaces; no pairing extension or operator square is an input. -/
noncomputable section
open scoped TensorProduct
namespace Feit.RationalLatticePairingR8
open RationalLatticeOperatorsR8
variable (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
variable (p : X →+ Y →+ ℤ)

def castPair (x : X) : Y →ₗ[ℤ] ℚ where
  toFun y := (p x y : ℚ)
  map_add' y z := by simp
  map_smul' c y := by simp [zsmul_eq_mul]

def rightPair (x : X) : RationalSpace Y →ₗ[ℚ] ℚ :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun q : ℚ => q • castPair X Y p x
      map_add' := by intros; simp [add_smul]
      map_smul' := by intros; simp [smul_smul] }

@[simp] theorem rightPair_tmul (x : X) (q : ℚ) (y : Y) :
    rightPair X Y p x (q ⊗ₜ[ℤ] y)=q*(p x y : ℚ) := rfl

def rightLinear : X →ₗ[ℤ] (RationalSpace Y →ₗ[ℚ] ℚ) where
  toFun := rightPair X Y p
  map_add' x x' := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro q y
    change q*(p (x+x') y : ℚ)=q*(p x y : ℚ)+q*(p x' y : ℚ)
    simp [map_add,mul_add]
  map_smul' c x := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro q y
    change q*(p (c • x) y : ℚ)=c • (q*(p x y : ℚ))
    simp [map_zsmul,zsmul_eq_mul,mul_left_comm]

def pairing : RationalSpace X →ₗ[ℚ] RationalSpace Y →ₗ[ℚ] ℚ :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun q : ℚ => q • rightLinear X Y p
      map_add' := by intros; simp [add_smul]
      map_smul' := by intros; simp [smul_smul] }

theorem pairing_tmul (q q' : ℚ) (x : X) (y : Y) :
    pairing X Y p (q ⊗ₜ[ℤ] x) (q' ⊗ₜ[ℤ] y)=(q*q')*(p x y : ℚ) := by
  change q*(q'*(p x y : ℚ))=(q*q')*(p x y : ℚ)
  exact (mul_assoc _ _ _).symm

@[simp] theorem pairing_integral (x : X) (y : Y) :
    pairing X Y p (integral X x) (integral Y y)=(p x y : ℚ) := by
  change pairing X Y p (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y)=_
  rw [pairing_tmul]
  simp

theorem extension_adjoint (f : X →+ X) (g : Y →+ Y)
    (h : ∀x y,p (f x) y=p x (g y))
    (x : RationalSpace X) (y : RationalSpace Y) :
    pairing X Y p (extension X X f x) y=
      pairing X Y p x (extension Y Y g y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul q x =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul q' y => simp only [extension_tmul,pairing_tmul,h]
    | add y z hy hz => simp only [map_add,hy,hz]
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]

theorem integral_injective_left (hp : Function.Injective p) :
    Function.Injective (integral X) := by
  intro x x' h
  apply hp
  apply AddMonoidHom.ext
  intro y
  have heq := congrArg (fun z => pairing X Y p z (integral Y y)) h
  simp only [pairing_integral] at heq
  exact Int.cast_injective heq

end Feit.RationalLatticePairingR8
