import Feit.B3CentralScalarPowersR44

/-! The original order-six parameter has an order-twelve simply connected
lift. The displayed normalizer representatives invert it and send it to
its seventh power. No commutation or involutivity of these representatives
is assumed. Their applicability to the same rational form is a precise
original source input, not inferred from the abstract Weyl group. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderSixSelectedPowersR47

variable {D C : Type*} [Group D] [CommGroup C]

theorem coprime_residues (n : ℕ) (hn : n.Coprime 12) :
    n % 12 = 1 ∨ n % 12 = 11 ∨ n % 12 = 5 ∨ n % 12 = 7 := by
  have hg : Nat.gcd (n % 12) 12 = 1 := by
    calc
      Nat.gcd (n % 12) 12 = Nat.gcd 12 n := (Nat.gcd_rec 12 n).symm
      _ = Nat.gcd n 12 := Nat.gcd_comm 12 n
      _ = 1 := hn
  have hlt : n % 12 < 12 := Nat.mod_lt n (by decide)
  interval_cases hr : n % 12 <;> first | omega | norm_num [hr] at hg

def selectedConjugator (u w : D) (n : ℕ) : D :=
  if n % 12 = 1 then 1 else if n % 12 = 11 then u
  else if n % 12 = 5 then w * u else w

private theorem conjugate_pow (g y : D) (b a : ℕ)
    (hg : g * y * g⁻¹ = y ^ b) :
    g * y ^ a * g⁻¹ = y ^ (b * a) := by
  change (MulAut.conj g) (y ^ a) = _
  rw [map_pow, show (MulAut.conj g) y = y ^ b from hg, ← pow_mul]

theorem selected_power (y u w : D) (hy12 : y ^ 12 = 1)
    (hu : u * y * u⁻¹ = y ^ 11) (hw : w * y * w⁻¹ = y ^ 7)
    (n : ℕ) (hn : n.Coprime 12) :
    selectedConjugator u w n * y ^ n * (selectedConjugator u w n)⁻¹ = y := by
  rcases coprime_residues n hn with hr | hr | hr | hr
  · simp only [selectedConjugator, hr, if_pos, one_mul, inv_one, mul_one]
    rw [pow_eq_pow_mod n hy12, hr, pow_one]
  · have hp : y ^ n = y ^ 11 := by rw [pow_eq_pow_mod n hy12, hr]
    simp only [selectedConjugator, hr, show ¬ (11 : ℕ) = 1 by decide, if_false,
      if_pos, hp]
    rw [conjugate_pow u y 11 11 hu, pow_eq_pow_mod 121 hy12]
    norm_num
  · have hp : y ^ n = y ^ 5 := by rw [pow_eq_pow_mod n hy12, hr]
    simp only [selectedConjugator, hr, show ¬ (5 : ℕ) = 1 by decide,
      show ¬ (5 : ℕ) = 11 by decide, if_false, if_pos, hp]
    calc
      (w * u) * y ^ 5 * (w * u)⁻¹ = w * (u * y ^ 5 * u⁻¹) * w⁻¹ := by group
      _ = w * y ^ 55 * w⁻¹ := by rw [conjugate_pow u y 11 5 hu]
      _ = y ^ 385 := by rw [conjugate_pow w y 7 55 hw]
      _ = y := by rw [pow_eq_pow_mod 385 hy12]; norm_num
  · have hp : y ^ n = y ^ 7 := by rw [pow_eq_pow_mod n hy12, hr]
    simp only [selectedConjugator, hr, show ¬ (7 : ℕ) = 1 by decide,
      show ¬ (7 : ℕ) = 11 by decide, show ¬ (7 : ℕ) = 5 by decide, if_false, hp]
    rw [conjugate_pow w y 7 7 hw, pow_eq_pow_mod 49 hy12]
    norm_num

theorem selected_fixed (F : MulAut D) (u w : D)
    (huF : F u = u) (hwF : F w = w) (n : ℕ) :
    F (selectedConjugator u w n) = selectedConjugator u w n := by
  unfold selectedConjugator
  split_ifs <;> simp only [map_one, map_mul, huF, hwF]

theorem original_lift_power
    (iota : C →* D) (hcentral : ∀ c g, Commute (iota c) g)
    (sigma : MulAut C) (F : MulAut D)
    (t eps : C) (heps : eps ^ 2 = 1) (ht : sigma t = eps * t)
    (y u w : D) (hy12 : y ^ 12 = 1)
    (hu : u * y * u⁻¹ = y ^ 11) (hw : w * y * w⁻¹ = y ^ 7)
    (huF : F u = u) (hwF : F w = w)
    (m : ℕ) (hn : (2 * m + 1).Coprime 12) :
    sigma (t ^ (2 * m)) = t ^ (2 * m) ∧
    F (selectedConjugator u w (2 * m + 1)) = selectedConjugator u w (2 * m + 1) ∧
    selectedConjugator u w (2 * m + 1) * (iota t * y) ^ (2 * m + 1) *
        (selectedConjugator u w (2 * m + 1))⁻¹ =
      iota (t ^ (2 * m)) * (iota t * y) := by
  refine ⟨B3CentralScalarPowersR44.even_scalar_fixed sigma t eps heps ht m,
    selected_fixed F u w huF hwF (2 * m + 1), ?_⟩
  exact B3CentralScalarPowersR44.conjugate_lift_odd_power iota hcentral t y
    (selectedConjugator u w (2 * m + 1)) m (selected_power y u w hy12 hu hw _ hn)

end Feit.E7OrderSixSelectedPowersR47
