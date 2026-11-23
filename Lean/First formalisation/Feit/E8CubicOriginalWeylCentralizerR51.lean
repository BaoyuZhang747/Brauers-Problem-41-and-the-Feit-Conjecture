import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.SetTheory.Cardinal.Finite

/-! The original order-thirty Weyl centralizer count. Its faithful action
on the same irreducible rational lattice embeds its centralizer into the
units of the thirty-th cyclotomic number field. Mathlib's exact torsion
order theorem supplies the root bound; the original w supplies the lower
bound. No centralizer cardinal or root bound is assumed. The actual
commuting-algebra embedding is supplied by the original lattice application.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalWeylCentralizerR51

variable {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {30} ℚ K]

theorem original_cyclotomic_thirty_torsion (u : Kˣ) (hu : IsOfFinOrder u) :
    u ^ 30 = 1 := by
  letI : NeZero (orderOf u) := ⟨hu.orderOf_pos.ne'⟩
  have hp : IsPrimitiveRoot (u : K) (orderOf u) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.orderOf u)
  have hd := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hp
  have ht : NumberField.Units.torsionOrder K = 30 := by
    simpa only [if_pos (by decide : Even (30 : ℕ))] using
      (IsCyclotomicExtension.Rat.torsionOrder_eq (n := 30) (K := K))
  rw [ht] at hd
  exact orderOf_dvd_iff_pow_eq_one.mp hd

theorem original_weyl_centralizer_card
    {W : Type*} [Group W] [Finite W] (w : W) (hw : orderOf w = 30)
    (rho : Subgroup.centralizer ({w} : Set W) →* Kˣ)
    (hinj : Function.Injective rho) :
    Nat.card (Subgroup.centralizer ({w} : Set W)) = 30 := by
  let C := Subgroup.centralizer ({w} : Set W)
  let j : C → rootsOfUnity 30 K := fun c =>
    ⟨rho c, (mem_rootsOfUnity 30 (rho c)).mpr
      (original_cyclotomic_thirty_torsion (rho c)
        (hinj.isOfFinOrder_iff.mpr (isOfFinOrder_of_finite c)))⟩
  have hj : Function.Injective j := by
    intro x y h
    exact hinj (congrArg Subtype.val h)
  have hupper : Nat.card C ≤ 30 :=
    (Nat.card_le_card_of_injective j hj).trans (card_rootsOfUnity K 30)
  let wc : C := ⟨w, (Subgroup.mem_centralizer_singleton_iff).mpr rfl⟩
  have hwc : orderOf wc = 30 := (Subgroup.orderOf_coe wc).symm.trans hw
  have hd : 30 ∣ Nat.card C := by
    simpa only [hwc] using orderOf_dvd_natCard wc
  exact le_antisymm hupper (Nat.le_of_dvd (Nat.card_pos (α := C)) hd)

end Feit.E8CubicOriginalWeylCentralizerR51
