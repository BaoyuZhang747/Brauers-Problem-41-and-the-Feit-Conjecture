import Feit.B3LinearOriginalHLNormalizationR50

/-! The four elementary evaluations of the SAME order-four inducing line.
The primitive cyclic-generator dictionary sends g to I; no finite-field or
root-system theory is reconstructed. These evaluations feed the original
torus-coordinate correction and positive-field arguments separately. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalKappaR50

variable {H : Type*} [CommGroup H]
  (g : H) (hg : ∀ x : H, ∃ n : ℕ, g^n=x)
  (kappa : H →* ℂˣ) (hkg : (kappa g : ℂ)=Complex.I)

include hg hkg in
theorem original_kappa_four (x : H) : (kappa x : ℂ)^4=1 := by
  obtain ⟨n, rfl⟩ := hg x
  rw [map_pow, Units.val_pow_eq_pow_val, hkg]
  calc
    (Complex.I^n)^4=(Complex.I^4)^n := by
      rw [←pow_mul, ←pow_mul, Nat.mul_comm n 4]
    _=1 := by rw [Complex.I_pow_four, one_pow]

include hg hkg in
theorem original_square_kappa_square (x : H) (hx : IsSquare x) :
    (kappa x : ℂ)^2=1 := by
  obtain ⟨y, rfl⟩ := hx.exists_sq
  calc
    (kappa (y^2) : ℂ)^2=(kappa y : ℂ)^4 := by
      rw [map_pow, Units.val_pow_eq_pow_val, ←pow_mul]
    _=1 := original_kappa_four g hg kappa hkg y

include hg hkg in
theorem original_nonsquare_kappa_square (x : H) (hx : ¬IsSquare x) :
    (kappa (x^2) : ℂ)=-1 := by
  obtain ⟨n, hn⟩ := hg x
  have hodd : Odd n := Nat.not_even_iff_odd.mp (by
    intro he
    exact hx (hn ▸ he.isSquare_pow g))
  rw [←hn, map_pow, Units.val_pow_eq_pow_val, map_pow, Units.val_pow_eq_pow_val, hkg]
  calc
    (Complex.I^n)^2=(Complex.I^2)^n := by
      rw [←pow_mul, ←pow_mul, Nat.mul_comm n 2]
    _=-1 := by rw [Complex.I_sq, hodd.neg_one_pow]

include hg hkg in
theorem original_square_kappa_odd_power (x : H) (hx : IsSquare x)
    (p : ℕ) (hp : Odd p) : kappa (x^p)=kappa x := by
  have hsq := original_square_kappa_square g hg kappa hkg x hx
  apply Units.ext
  rw [map_pow, Units.val_pow_eq_pow_val]
  obtain ⟨m, rfl⟩ := hp.exists_bit1
  rw [pow_add, pow_mul, hsq, one_pow, pow_one, one_mul]

#check original_kappa_four
#check original_square_kappa_square
#check original_nonsquare_kappa_square
#check original_square_kappa_odd_power
end Feit.B3LinearOriginalKappaR50
