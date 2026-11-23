import Feit.FiniteFieldPowerIndexR3
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! Exact integer-power kernels on finite cyclic scalar groups. The linear
application uses mathlib's equivalence for the whole actual SL center. No
character exponent or source-specific central value is assumed here. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.FiniteCyclicPowerKernelR6

theorem zpow_kernel_eq (G : Type*) [CommGroup G] (E : ℤ) :
    (zpowGroupHom E : G →* G).ker = (powMonoidHom E.natAbs : G →* G).ker := by
  ext x
  exact pow_natAbs_eq_one.symm

theorem zpow_kernel_card (G : Type*) [CommGroup G] [IsCyclic G] [Finite G] (E : ℤ) :
    Nat.card (zpowGroupHom E : G →* G).ker = Nat.gcd (Nat.card G) E.natAbs := by
  rw [zpow_kernel_eq,IsCyclic.card_powMonoidHom_ker]

def kernelEquivOfValues {G H A : Type*} [Group G] [CommGroup H] [Group A]
    (e : G ≃* H) (ι : H →* A) (hι : Function.Injective ι)
    (χ : G →* A) (E : ℤ) (hχ : ∀x,χ x=ι (e x)^E) :
    χ.ker ≃* (zpowGroupHom E : H →* H).ker where
  toFun x := ⟨e x.val,by
    change e x.val ^ E=1
    apply hι
    rw [map_zpow,map_one,← hχ]
    exact x.property⟩
  invFun y := ⟨e.symm y.val,by
    change χ (e.symm y.val)=1
    rw [hχ,e.apply_symm_apply,← map_zpow]
    have hy : y.val ^ E=1 := y.property
    rw [hy,map_one]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_mul' _ _ := Subtype.ext (e.map_mul _ _)

theorem kernel_card_of_values {G H A : Type*} [Group G] [CommGroup H] [Group A]
    [IsCyclic H] [Finite H] (e : G ≃* H) (ι : H →* A) (hι : Function.Injective ι)
    (χ : G →* A) (E : ℤ) (hχ : ∀x,χ x=ι (e x)^E) :
    Nat.card χ.ker = Nat.gcd (Nat.card H) E.natAbs := by
  rw [Nat.card_congr (kernelEquivOfValues e ι hι χ E hχ).toEquiv,zpow_kernel_card]

def linearCenterEquiv (F : Type*) [Field F] (n : ℕ) (hn : 0<n) :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F) ≃* rootsOfUnity n F := by
  exact (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (R:=F) (⟨0,hn⟩ : Fin n)).trans
    (MulEquiv.subgroupCongr (by rw [Fintype.card_fin]))

theorem rootsOfUnity_eq_power_kernel (F : Type*) [Field F] (n : ℕ) :
    rootsOfUnity n F=(powMonoidHom n : Fˣ →* Fˣ).ker := by
  ext x
  rfl

theorem linear_center_card (F : Type*) [Field F] [Finite F] (n : ℕ) (hn : 0<n) :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F))=
      Nat.gcd n (Nat.card F-1) := by
  rw [Nat.card_congr (linearCenterEquiv F n hn).toEquiv,
    rootsOfUnity_eq_power_kernel,IsCyclic.card_powMonoidHom_ker,Nat.card_units,Nat.gcd_comm]

theorem linear_center_isCyclic (F : Type*) [Field F] [Finite F] (n : ℕ) (hn : 0<n) :
    IsCyclic (Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F)) :=
  isCyclic_of_injective (linearCenterEquiv F n hn).toMonoidHom
    (linearCenterEquiv F n hn).injective

theorem linear_center_power_kernel_card (F : Type*) [Field F] [Finite F]
    (n : ℕ) (hn : 0<n) (E : ℤ) :
    Nat.card {z : Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F) // z^E=1}=
        Nat.gcd (Nat.gcd n (Nat.card F-1)) E.natAbs := by
  let e := linearCenterEquiv F n hn
  let ek : {z : Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F) // z^E=1} ≃
      (zpowGroupHom E : rootsOfUnity n F →* rootsOfUnity n F).ker :=
    { toFun := fun z => ⟨e z.val,by change e z.val ^ E=1; rw [← map_zpow,z.property,map_one]⟩
      invFun := fun z => ⟨e.symm z.val,by
        rw [← map_zpow]
        have hz : z.val^E=1 := z.property
        rw [hz,map_one]⟩
      left_inv := fun z => Subtype.ext (e.symm_apply_apply z.val)
      right_inv := fun z => Subtype.ext (e.apply_symm_apply z.val) }
  rw [Nat.card_congr ek,zpow_kernel_card]
  rw [← Nat.card_congr e.toEquiv,linear_center_card F n hn]

end Feit.FiniteCyclicPowerKernelR6
