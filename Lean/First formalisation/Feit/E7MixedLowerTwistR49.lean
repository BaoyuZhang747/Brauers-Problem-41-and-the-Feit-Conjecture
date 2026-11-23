import Feit.E7MixedFactorSignR48

/-! The twisted lower-line relation follows from the literal product
generators L and delta, the field power on delta, and eta^(p-1)=s.
This is the manuscript's original calculation, not an invariance input. -/
noncomputable section
namespace Feit.E7MixedLowerTwistR49

variable {B K : Type*} [Group B] [CommGroup K]

theorem original_twist (L : Subgroup B) (delta : B)
    (hgen : L ⊔ Subgroup.zpowers delta = ⊤)
    (F : MulAut B) (hL : ∀ l : L, F l.val = l.val)
    (p : ℕ) (hp : 0 < p) (hdelta : F delta = delta^p)
    (beta lambda : B →* K) (hlambda : ∀ l : L, lambda l.val = 1)
    (eta s : K) (hbeta : beta delta = eta) (hsign : lambda delta = s)
    (hs : s^2=1) (heta : eta^(p-1)=s) :
    ∀ b, beta (F b) = (lambda b)⁻¹ * beta b := by
  let left : B →* K := beta.comp F.toMonoidHom
  let right : B →* K := lambda⁻¹ * beta
  have hL' : L ≤ left.eqLocus right := by
    intro l hl
    change beta (F l) = (lambda l)⁻¹ * beta l
    rw [hL ⟨l,hl⟩,hlambda ⟨l,hl⟩,inv_one,one_mul]
  have hd' : delta ∈ left.eqLocus right := by
    change beta (F delta) = (lambda delta)⁻¹ * beta delta
    rw [hdelta,map_pow,hbeta,hsign]
    have hsi : s⁻¹=s := by
      apply inv_eq_of_mul_eq_one_left
      simpa only [pow_two] using hs
    rw [hsi]
    calc
      eta^p=eta^((p-1)+1) := by rw [Nat.sub_add_cancel hp]
      _=s*eta := by rw [pow_add,heta,pow_one]
  have hall : (⊤ : Subgroup B) ≤ left.eqLocus right := by
    rw [←hgen]
    exact sup_le hL' (Subgroup.zpowers_le.mpr hd')
  intro b
  exact hall (show b∈(⊤ : Subgroup B) from trivial)

#check original_twist
end Feit.E7MixedLowerTwistR49
