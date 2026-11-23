import Feit.CyclicQuotientActionExtension
import Mathlib.Data.ZMod.Basic

/-! An actual cyclic action from a periodic group endomorphism. The
external generator retains the prescribed period even if the action has
a smaller order. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclicActionOfPeriod

variable {G : Type*} [Group G] (F : G →* G) (f : ℕ)
    (hf : 0 < f) (hperiod : ∀ g : G, F^[f] g = g)

include hf hperiod in
theorem bijective : Function.Bijective F := by
  have he : (f - 1).succ = f := Nat.sub_add_cancel hf
  constructor
  · intro x y h
    have h' := congrArg (F^[f - 1]) h
    simpa only [← Function.iterate_succ_apply, he, hperiod] using h'
  · intro x
    refine ⟨F^[f - 1] x, ?_⟩
    rw [← Function.iterate_succ_apply' F (f - 1) x, he, hperiod]

def automorphism : MulAut G := MulEquiv.ofBijective F (bijective F f hf hperiod)

@[simp] theorem automorphism_apply (g : G) : automorphism F f hf hperiod g = F g := rfl

theorem automorphism_pow_apply (k : ℕ) (g : G) :
    (automorphism F f hf hperiod ^ k) g = F^[k] g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih, automorphism_apply,
      Function.iterate_succ_apply']

theorem automorphism_power : automorphism F f hf hperiod ^ f = 1 := by
  ext g
  simpa only [automorphism_pow_apply, MulAut.one_apply] using hperiod g

def integerPowers : ℤ →+ Additive (MulAut G) where
  toFun z := Additive.ofMul (automorphism F f hf hperiod ^ z)
  map_zero' := by simp
  map_add' z w := by simp only [zpow_add]; rfl

def action : Multiplicative (ZMod f) →* MulAut G :=
  (ZMod.lift f ⟨integerPowers F f hf hperiod, by
    change automorphism F f hf hperiod ^ (f : ℤ) = 1
    simpa only [zpow_natCast] using automorphism_power F f hf hperiod⟩).toMultiplicativeLeft

@[simp] theorem action_generator :
    action F f hf hperiod (Multiplicative.ofAdd (1 : ZMod f)) =
      automorphism F f hf hperiod := by
  have h := ZMod.lift_coe f
    (⟨integerPowers F f hf hperiod, by
      change automorphism F f hf hperiod ^ (f : ℤ) = 1
      simpa only [zpow_natCast] using automorphism_power F f hf hperiod⟩) (1 : ℤ)
  simpa [integerPowers, action, AddMonoidHom.coe_toMultiplicativeLeft] using
    congrArg Additive.toMul h

abbrev Extension := G ⋊[action F f hf hperiod] Multiplicative (ZMod f)

def generator : Extension F f hf hperiod :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod f))

theorem generator_order : orderOf (generator F f hf hperiod) = f := by
  rw [generator, orderOf_injective SemidirectProduct.inr
    SemidirectProduct.inr_injective]
  exact ZMod.addOrderOf_one f

theorem generator_power : generator F f hf hperiod ^ f = 1 := by
  have h := pow_orderOf_eq_one (generator F f hf hperiod)
  rw [generator_order] at h
  exact h

theorem generator_conjugation (g : G) :
    generator F f hf hperiod * SemidirectProduct.inl g *
      (generator F f hf hperiod)⁻¹ = SemidirectProduct.inl (F g) := by
  rw [generator, ← map_inv, ← SemidirectProduct.inl_aut, action_generator]
  rfl

end Feit.CyclicActionOfPeriod
