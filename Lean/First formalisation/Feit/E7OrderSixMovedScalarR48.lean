import Feit.E7OrderSixSelectedPowersR47

/-! The nine moved-component labels in the faithful order-six form use
opposition only, not the component-swapping representative. The original
lift has y^6=iota(eps). For exponent residues5/7 the SAME parameter acquires
the central sign eps, giving the manuscript scalar eps*t^(a-1).
No Galois character conclusion is assumed; this is its literal parameter
calculation. The actual rational opposition and scalar identities remain
precise original source inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderSixMovedScalarR48
open E7OrderSixSelectedPowersR47

variable {C D : Type*} [CommGroup C] [Group D]

def selectedOpposition (u : D) (n : ℕ) : D :=
  if n % 12 = 11 ∨ n % 12 = 5 then u else 1

def scalarSign (eps : C) (n : ℕ) : C :=
  if n % 12 = 5 ∨ n % 12 = 7 then eps else 1

private theorem inverter_pow (u y : D) (a : ℕ)
    (hu : u * y * u⁻¹ = y ^ 11) :
    u * y ^ a * u⁻¹ = y ^ (11 * a) := by
  change (MulAut.conj u) (y ^ a) = _
  rw [map_pow, show (MulAut.conj u) y = y ^ 11 from hu, ← pow_mul]

theorem original_moved_power (iota : C →* D) (eps : C) (y u : D)
    (hy12 : y ^ 12 = 1) (hy6 : y ^ 6 = iota eps)
    (hu : u * y * u⁻¹ = y ^ 11) (n : ℕ) (hn : n.Coprime 12) :
    selectedOpposition u n * y ^ n * (selectedOpposition u n)⁻¹ =
      iota (scalarSign eps n) * y := by
  have hy7 : y ^ 7 = iota eps * y := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, pow_one, hy6]
  rcases coprime_residues n hn with hr | hr | hr | hr
  · have hp : y ^ n = y := by rw [pow_eq_pow_mod n hy12, hr, pow_one]
    simp only [selectedOpposition, scalarSign, hr, hp]
    norm_num
  · have hp : y ^ n = y ^ 11 := by rw [pow_eq_pow_mod n hy12, hr]
    have hc : u * y ^ 11 * u⁻¹ = y := by
      rw [inverter_pow u y 11 hu, pow_eq_pow_mod 121 hy12]
      norm_num
    simp [selectedOpposition, scalarSign, hr, hp, hc]
  · have hp : y ^ n = y ^ 5 := by rw [pow_eq_pow_mod n hy12, hr]
    have hc : u * y ^ 5 * u⁻¹ = iota eps * y := by
      rw [inverter_pow u y 5 hu, pow_eq_pow_mod 55 hy12]
      exact hy7
    simp [selectedOpposition, scalarSign, hr, hp, hc]
  · have hp : y ^ n = y ^ 7 := by rw [pow_eq_pow_mod n hy12, hr]
    simp [selectedOpposition, scalarSign, hr, hp, hy7]

theorem selected_opposition_fixed (F : MulAut D) (u : D) (huF : F u = u) (n : ℕ) :
    F (selectedOpposition u n) = selectedOpposition u n := by
  unfold selectedOpposition
  split_ifs <;> simp only [huF, map_one]

theorem original_moved_lift_power
    (iota : C →* D) (hcentral : ∀ c g, Commute (iota c) g)
    (sigma : MulAut C) (F : MulAut D)
    (t eps : C) (heps : eps ^ 2 = 1) (hepsF : sigma eps = eps)
    (ht : sigma t = eps * t)
    (y u : D) (hy12 : y ^ 12 = 1) (hy6 : y ^ 6 = iota eps)
    (hu : u * y * u⁻¹ = y ^ 11) (huF : F u = u)
    (m : ℕ) (hn : (2 * m + 1).Coprime 12) :
    sigma (scalarSign eps (2 * m + 1) * t ^ (2 * m)) =
      scalarSign eps (2 * m + 1) * t ^ (2 * m) ∧
    F (selectedOpposition u (2 * m + 1)) = selectedOpposition u (2 * m + 1) ∧
    selectedOpposition u (2 * m + 1) * (iota t * y) ^ (2 * m + 1) *
        (selectedOpposition u (2 * m + 1))⁻¹ =
      iota (scalarSign eps (2 * m + 1) * t ^ (2 * m)) * (iota t * y) := by
  have hs : sigma (scalarSign eps (2 * m + 1)) = scalarSign eps (2 * m + 1) := by
    unfold scalarSign
    split_ifs <;> simp only [hepsF,map_one]
  refine ⟨by rw [map_mul,hs,B3CentralScalarPowersR44.even_scalar_fixed sigma t eps heps ht m],
    selected_opposition_fixed F u huF _, ?_⟩
  let g := selectedOpposition u (2 * m + 1)
  let c := scalarSign eps (2 * m + 1)
  have hc := original_moved_power iota eps y u hy12 hy6 hu (2 * m + 1) hn
  have hcomm := hcentral (t ^ (2 * m + 1)) g
  calc
    g * (iota t * y) ^ (2 * m + 1) * g⁻¹ =
        g * (iota (t ^ (2 * m + 1)) * y ^ (2 * m + 1)) * g⁻¹ := by
      rw [(hcentral t y).mul_pow,map_pow]
    _ = iota (t ^ (2 * m + 1)) * (g * y ^ (2 * m + 1) * g⁻¹) := by
      rw [← mul_assoc g,← hcomm.eq]
      simp only [mul_assoc]
    _ = iota (t ^ (2 * m + 1)) * (iota c * y) := by rw [hc]
    _ = iota (c * t ^ (2 * m)) * (iota t * y) := by
      rw [← mul_assoc,← map_mul]
      have he : t ^ (2 * m + 1) * c = (c * t ^ (2 * m)) * t := by
        rw [pow_add,pow_one]
        ac_rfl
      rw [he,map_mul,mul_assoc]

end Feit.E7OrderSixMovedScalarR48
