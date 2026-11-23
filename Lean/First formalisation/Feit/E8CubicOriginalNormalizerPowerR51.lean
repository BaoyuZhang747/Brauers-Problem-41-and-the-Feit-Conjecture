import Feit.E8CubicOriginalTorusLangNormR51
import Mathlib.GroupTheory.OrderOfElement

/-! The rational normalizer representative acts by the inverse Q power
on the SAME F-fixed torus element. The Qw point formula is the original
character-lattice dictionary; inverse-power action is derived here. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalNormalizerPowerR51
open LangNormCarrier

theorem original_weyl_inverse_power
    {T : Type*} [Group T] (F : T →* T) (w : MulAut T)
    (Q a : ℕ) (n : T) (hn : F n = n)
    (hQw : F n = (w n) ^ Q)
    (ha : Q * a ≡ 1 [MOD orderOf n]) : w n = n ^ a := by
  have ho : orderOf (w n) = orderOf n := orderOf_injective w.toMonoidHom w.injective n
  have hp : (w n) ^ (Q * a) = w n := by
    have he := pow_eq_pow_of_modEq (by simpa only [ho] using ha) (pow_orderOf_eq_one (w n))
    simpa only [pow_one] using he
  calc
    w n = (w n) ^ (Q * a) := hp.symm
    _ = ((w n) ^ Q) ^ a := pow_mul _ _ _
    _ = n ^ a := by rw [← hQw, hn]

theorem original_norm_normalizer_covariance
    {T : Type*} [Group T] (F : T →* T) (w : MulAut T)
    (hcomm : Function.Commute F w) (x : T) (r : ℕ) :
    w (twistedProduct F x r) = twistedProduct F (w x) r := by
  induction r with
  | zero => simp [twistedProduct]
  | succ r ih =>
    rw [twistedProduct, map_mul, ih, twistedProduct]
    rw [(hcomm.iterate_left r x).symm]

end Feit.E8CubicOriginalNormalizerPowerR51
