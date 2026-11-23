import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

/-! Original equal-cusp rational power conjugacy. The k/g/reflection equations
are equations of the actual orthogonal representatives, not just their images
in the component group. They yield fixed representatives in the three ordinary
cases. In the remaining c odd/y=1/tau=0 case the literal central-charge formula
forces the coefficient exponent to be 1 mod 4. The actual quotient, Frobenius,
coordinate and central-character identifications remain original inputs.
No connected-centralizer Lang law is enlarged to a full stabilizer law. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalRationalPowerR57

private theorem conj_eq_of_commute {H : Type*} [Group H] {u v : H}
    (h : Commute u v) : u * v * u⁻¹ = v := by
  rw [h.eq, mul_assoc, mul_inv_cancel, mul_one]

/-- The actual reflection, or its product with the SAME g, is rational in
each nonexceptional case. All relations are upstairs representative equations. -/
theorem original_rational_inverter
    {H D : Type*} [Group H] [Group D]
    (F0 F : H →* H) (pi : H →* D) (k g reflection : H) (s : D)
    (x c : ℕ) (y tau : Bool)
    (hk2 : k ^ 2 = 1) (hkg : Commute k g) (hg2 : g ^ 2 = k ^ c)
    (hF0r : F0 reflection = reflection)
    (hF0g : F0 g = k ^ tau.toNat * g)
    (hF : ∀ z, F z = (k ^ x * g ^ y.toNat) * F0 z * (k ^ x * g ^ y.toNat)⁻¹)
    (hkr : Commute k reflection)
    (hrg : reflection * g * reflection⁻¹ = g⁻¹)
    (hinverts : pi reflection * s * (pi reflection)⁻¹ = s⁻¹)
    (hgcentral : Commute (pi g) s)
    (hcase : c % 2 = 0 ∨ y = false ∨ tau = true) :
    ∃ h : H, F h = h ∧ pi h * s * (pi h)⁻¹ = s⁻¹ := by
  have hrgInv : reflection * g⁻¹ = g * reflection := by
    calc
      reflection * g⁻¹ = (reflection * g * reflection⁻¹)⁻¹ * reflection := by group
      _ = g * reflection := by rw [hrg]; simp
  have hgr : g * reflection * g⁻¹ = g ^ 2 * reflection := by
    calc
      g * reflection * g⁻¹ = g * (reflection * g⁻¹) := mul_assoc _ _ _
      _ = g * (g * reflection) := by rw [hrgInv]
      _ = g ^ 2 * reflection := by simp only [pow_two, mul_assoc]
  have hFr : F reflection = k ^ (c * y.toNat) * reflection := by
    cases y with
    | false =>
      rw [hF, hF0r]
      simpa only [Bool.toNat_false, pow_zero, mul_one, Nat.mul_zero, one_mul]
        using conj_eq_of_commute (hkr.pow_left x)
    | true =>
      simp only [Bool.toNat_true, pow_one, Nat.mul_one]
      rw [hF, hF0r]
      simp only [Bool.toNat_true, pow_one]
      calc
        (k ^ x * g) * reflection * (k ^ x * g)⁻¹ =
            k ^ x * (g * reflection * g⁻¹) * (k ^ x)⁻¹ := by group
        _ = k ^ x * (g ^ 2 * reflection) * (k ^ x)⁻¹ := by rw [hgr]
        _ = g ^ 2 * reflection := conj_eq_of_commute
          (((hkg.pow_left x).pow_right 2).mul_right (hkr.pow_left x))
        _ = k ^ c * reflection := by rw [hg2]
  have hFg : F g = k ^ tau.toNat * g := by
    rw [hF, hF0g]
    apply conj_eq_of_commute
    have hk : Commute (k ^ x * g ^ y.toNat) k :=
      ((Commute.refl k).pow_left x).mul_left (hkg.symm.pow_left y.toNat)
    have hg : Commute (k ^ x * g ^ y.toNat) g :=
      (hkg.pow_left x).mul_left ((Commute.refl g).pow_left y.toNat)
    exact (hk.pow_right tau.toNat).mul_right hg
  rcases hcase with hc | hy | ht
  · have hkc : k ^ c = 1 := by rw [pow_eq_pow_mod c hk2, hc, pow_zero]
    refine ⟨reflection, ?_, hinverts⟩
    cases y <;> simpa [hkc] using hFr
  · exact ⟨reflection, by simpa [hy] using hFr, hinverts⟩
  · by_cases hy : y = false
    · exact ⟨reflection, by simpa [hy] using hFr, hinverts⟩
    have hy' : y = true := by cases y <;> simp_all
    by_cases hc : c % 2 = 0
    · have hkc : k ^ c = 1 := by rw [pow_eq_pow_mod c hk2, hc, pow_zero]
      exact ⟨reflection, by simpa [hy', hkc] using hFr, hinverts⟩
    have hc1 : c % 2 = 1 := by have := Nat.mod_lt c (by decide : 0 < 2); omega
    have hkc : k ^ c = k := by rw [pow_eq_pow_mod c hk2, hc1, pow_one]
    refine ⟨g * reflection, ?_, ?_⟩
    · rw [map_mul, hFg, hFr, ht, hy', Bool.toNat_true, Nat.mul_one, pow_one, hkc]
      calc
        (k * g) * (k * reflection) = (k * (g * k)) * reflection := by group
        _ = (k * (k * g)) * reflection := by rw [hkg.symm.eq]
        _ = (k * k) * (g * reflection) := by group
        _ = g * reflection := by rw [← pow_two, hk2, one_mul]
    · rw [map_mul]
      calc
        (pi g * pi reflection) * s * (pi g * pi reflection)⁻¹ =
            pi g * (pi reflection * s * (pi reflection)⁻¹) * (pi g)⁻¹ := by group
        _ = pi g * s⁻¹ * (pi g)⁻¹ := by rw [hinverts]
        _ = s⁻¹ := conj_eq_of_commute hgcentral.inv_right

/-- The original signed fourth-root charge forces the actual coefficient
exponent to be 1 modulo 4; no abstract packet or character-field outcome. -/
theorem original_charge_exponent (u c b : ℕ) (hc : Odd c) (charge : ℂ)
    (hcharge : charge = (-1) ^ u * Complex.I ^ c)
    (hfixed : charge ^ b = charge) : b % 4 = 1 := by
  have hsign : ((-1 : ℂ) ^ u) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm u 2, pow_mul]
    norm_num
  have hi : (Complex.I ^ c) ^ 2 = -1 := by
    rw [← pow_mul, Nat.mul_comm c 2, pow_mul, Complex.I_sq]
    exact hc.neg_one_pow
  have hsquare : charge ^ 2 = -1 := by rw [hcharge, mul_pow, hsign, hi, one_mul]
  have hfour : charge ^ 4 = 1 := by
    calc
      charge ^ 4 = (charge ^ 2) ^ 2 := by rw [← pow_mul]
      _ = 1 := by rw [hsquare]; norm_num
  have hmod : charge ^ (b % 4) = charge := (pow_eq_pow_mod b hfour).symm.trans hfixed
  have hcases : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by
    have := Nat.mod_lt b (by decide : 0 < 4)
    omega
  rcases hcases with h0 | h1 | h2 | h3
  · have hz : charge = 1 := by simpa [h0] using hmod.symm
    rw [hz] at hsquare
    norm_num at hsquare
  · exact h1
  · have hz : charge = -1 := by simpa [h2, hsquare] using hmod.symm
    rw [hz] at hsquare
    norm_num at hsquare
  · have he : -charge = charge := by simpa [h3, pow_succ, hsquare] using hmod
    have htwo : (2 : ℂ) * charge = 0 := by linear_combination -he
    have hz : charge = 0 := (mul_eq_zero.mp htwo).resolve_left (by norm_num)
    rw [hz] at hsquare
    norm_num at hsquare

/-- Apply the actual representative equations, central character and root-power
action to the SAME original s. The rational point is returned in the dual group. -/
theorem original_rational_power
    {H D Z : Type*} [Group H] [Group D] [Group Z]
    (F0 F : H →* H) (Fdual : D →* D) (pi : H →* D)
    (hpiF : ∀ z, Fdual (pi z) = pi (F z))
    (k g reflection : H) (s : D) (x c u b : ℕ) (y tau : Bool)
    (hk2 : k ^ 2 = 1) (hkg : Commute k g) (hg2 : g ^ 2 = k ^ c)
    (hF0r : F0 reflection = reflection) (hF0g : F0 g = k ^ tau.toNat * g)
    (hF : ∀ z, F z = (k ^ x * g ^ y.toNat) * F0 z * (k ^ x * g ^ y.toNat)⁻¹)
    (hkr : Commute k reflection) (hrg : reflection * g * reflection⁻¹ = g⁻¹)
    (hinverts : 0 < c → pi reflection * s * (pi reflection)⁻¹ = s⁻¹)
    (hgcentral : Commute (pi g) s)
    (hs4 : s ^ 4 = 1) (hs2 : c = 0 → s ^ 2 = 1) (hb : Odd b)
    (kappa : Z →* ℂˣ) (omega : Z) (sigma : ℂ → ℂ)
    (hcharge : tau = false → (kappa omega : ℂ) = (-1) ^ u * Complex.I ^ (c * y.toNat))
    (hfixed : sigma (kappa omega) = (kappa omega : ℂ))
    (hpower : sigma (kappa omega) = (kappa omega : ℂ) ^ b) :
    ∃ h : D, Fdual h = h ∧ h * s ^ b * h⁻¹ = s := by
  have hb2 : b % 2 = 1 := Nat.odd_iff.mp hb
  by_cases hc0 : c = 0
  · have hsb : s ^ b = s := by rw [pow_eq_pow_mod b (hs2 hc0), hb2, pow_one]
    exact ⟨1, map_one Fdual, by simp [hsb]⟩
  have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by
    have := Nat.mod_lt b (by decide : 0 < 4)
    omega
  rcases hb4 with hb1 | hb3
  · have hsb : s ^ b = s := by rw [pow_eq_pow_mod b hs4, hb1, pow_one]
    exact ⟨1, map_one Fdual, by simp [hsb]⟩
  have hcase : c % 2 = 0 ∨ y = false ∨ tau = true := by
    by_contra hn
    have hc : Odd c := Nat.odd_iff.mpr (by
      have := Nat.mod_lt c (by decide : 0 < 2)
      omega)
    have hy : y = true := by
      cases y with
      | false => exact (hn (Or.inr (Or.inl rfl))).elim
      | true => rfl
    have ht : tau = false := by
      cases tau with
      | false => rfl
      | true => exact (hn (Or.inr (Or.inr rfl))).elim
    have hq : (kappa omega : ℂ) = (-1) ^ u * Complex.I ^ c := by
      simpa [hy] using hcharge ht
    have he := original_charge_exponent u c b hc (kappa omega) hq (hpower.symm.trans hfixed)
    omega
  obtain ⟨h, hFh, hh⟩ := original_rational_inverter F0 F pi k g reflection s x c y tau
    hk2 hkg hg2 hF0r hF0g hF hkr hrg (hinverts hcpos) hgcentral hcase
  have hs3 : s ^ 3 = s⁻¹ := by
    calc
      s ^ 3 = s ^ 4 * s⁻¹ := by group
      _ = s⁻¹ := by rw [hs4, one_mul]
  have hsb : s ^ b = s⁻¹ := by rw [pow_eq_pow_mod b hs4, hb3, hs3]
  refine ⟨pi h, (hpiF h).trans (congrArg pi hFh), ?_⟩
  rw [hsb]
  have he := congrArg (fun z : D => z⁻¹) hh
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using he

end Feit.OddDOriginalRationalPowerR57
