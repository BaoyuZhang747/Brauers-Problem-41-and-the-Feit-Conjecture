import Feit.FiniteTorusNormR3
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! The actual product of conjugates is unchanged by a coprime step
on a finite periodic orbit. In particular the square step on an odd
period gives the original torus norm. No carrier or form input is used. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteOddTorusNormR6
open FiniteTorusNormR3 FiniteTorusCharacterFourierR3

variable {T : Type*} [CommGroup T]

theorem normProduct_coprime_power (φ : MulAut T) (r k : ℕ)
    (hr : 0 < r) (hcoprime : r.Coprime k) (x : T)
    (hx : Function.IsPeriodicPt φ r x) :
    normProduct (φ ^ k) r x = normProduct φ r x := by
  let f : Fin r → Fin r := fun i => ⟨(k * i.val) % r, Nat.mod_lt _ hr⟩
  have hf : Function.Injective f := by
    intro i j he
    have hm : Nat.ModEq r (k * i.val) (k * j.val) := congrArg Fin.val he
    apply Fin.ext
    exact (hm.cancel_left_of_coprime hcoprime).eq_of_lt_of_lt i.isLt j.isLt
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩
  simp only [normProduct, Finset.prod_range]
  apply Fintype.prod_bijective f hb
  intro i
  change ((φ ^ k) ^ i.val) x = (φ ^ ((k * i.val) % r)) x
  rw [← pow_mul]
  simpa only [aut_pow_apply] using (hx.iterate_mod_apply (k * i.val)).symm

theorem normProduct_square_of_odd (φ : MulAut T) (r : ℕ) (ho : Odd r)
    (x : T) (hx : Function.IsPeriodicPt φ r x) :
    normProduct (φ ^ 2) r x = normProduct φ r x := by
  have hr : 0 < r := by obtain ⟨j, hj⟩ := ho; omega
  exact normProduct_coprime_power φ r 2 hr ho.coprime_two_right x hx

theorem normProduct_square_fixed (φ : MulAut T) (r : ℕ) (ho : Odd r)
    (x : fixedTorus φ r) :
    normProduct (φ ^ 2) r x.val = normProduct φ r x.val :=
  normProduct_square_of_odd φ r ho x.val x.property

end Feit.FiniteOddTorusNormR6
