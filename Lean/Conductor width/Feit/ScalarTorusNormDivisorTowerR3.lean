import Feit.ScalarTorusNormDivisorsR3

/-! The exact tower law on divisor-indexed torus carriers, with no casts
remaining in its public statement. -/

noncomputable section
namespace Feit.ScalarTorusNormDivisorTowerR3
open FiniteTorusNormR3 FiniteTorusNormTowerR3 ScalarTorusNormDivisorsR3
open FiniteTorusCharacterFourierR3

variable {T : Type*} [CommGroup T]

theorem normTo_tower (φ : MulAut T) (M m d : ℕ) (hd : 0 < d) (hm : 0 < m)
    (hdm : d ∣ m) (hmM : m ∣ M) :
    (normTo φ m d hdm).comp (normTo φ M m hmM) =
      normTo φ M d (dvd_trans hdm hmM) := by
  obtain ⟨s, rfl⟩ := hdm
  obtain ⟨t, rfl⟩ := hmM
  rw [normTo_mul φ d s hd, normTo_mul φ (d*s) t hm]
  ext x
  change normProduct (φ ^ d) s (normProduct (φ ^ (d*s)) t x.val) =
    normProduct (φ ^ d) (((d*s)*t)/d) x.val
  have hquot : ((d*s)*t)/d = s*t := by
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hd]
  rw [hquot, pow_mul, normProduct_tower]

variable {C : Type*} [CommGroup C]

theorem inflateTo_tower (φ : MulAut T) (M m d : ℕ) (hd : 0 < d) (hm : 0 < m)
    (hdm : d ∣ m) (hmM : m ∣ M) (χ : fixedTorus φ d →* C) :
    inflateTo φ M m hmM (inflateTo φ m d hdm χ) =
      inflateTo φ M d (dvd_trans hdm hmM) χ := by
  unfold inflateTo
  rw [MonoidHom.comp_assoc, normTo_tower φ M m d hd hm]

end Feit.ScalarTorusNormDivisorTowerR3
