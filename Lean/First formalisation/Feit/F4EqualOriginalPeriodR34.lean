import Feit.CyclicJoiningFixedFieldR29
import Mathlib.Data.Nat.Factorization.Basic

/-! The literal d=3^v3(f), n=f/d and the two original cyclic subgroups.
Only the original gamma order and ambient cardinality are group inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4EqualOriginalPeriodR34

def threePart (f : ℕ) : ℕ := 3 ^ f.factorization 3
def cofactor (f : ℕ) : ℕ := f / threePart f

theorem period_data (f : ℕ) (hf : 0 < f) :
    0 < threePart f ∧ 0 < cofactor f ∧ threePart f * cofactor f = f ∧
      Odd (threePart f) ∧ ¬ 3 ∣ cofactor f ∧
      Nat.Coprime (2 * cofactor f) (threePart f) := by
  have h3 : Nat.Prime 3 := by decide
  have hn : Nat.Coprime 3 (cofactor f) :=
    Nat.coprime_ordCompl h3 hf.ne'
  have h2n : Nat.Coprime (2 * cofactor f) 3 :=
    (by decide : Nat.Coprime 2 3).mul_left hn.symm
  refine ⟨Nat.ordProj_pos f 3, Nat.ordCompl_pos 3 hf.ne',
    Nat.ordProj_mul_ordCompl_eq_self f 3, ?_, ?_, ?_⟩
  · exact (by decide : Odd (3 : ℕ)).pow
  · exact Nat.not_dvd_ordCompl h3 hf.ne'
  · exact h2n.pow_right _

/-- The exact original E0 and E3, including f=1, are complementary. -/
theorem original_period_complement {E : Type*} [Group E] [Finite E]
    (f : ℕ) (hf : 0 < f) (gamma : E)
    (hgamma : orderOf gamma = 2 * f) (hcard : Nat.card E = 2 * f) :
    Nat.card (Subgroup.zpowers (gamma ^ threePart f)) = 2 * cofactor f ∧
      Nat.card (Subgroup.zpowers (gamma ^ (2 * cofactor f))) = threePart f ∧
      (Subgroup.zpowers (gamma ^ threePart f)).IsComplement'
        (Subgroup.zpowers (gamma ^ (2 * cofactor f))) := by
  obtain ⟨hd, hn, hprod, _, _, hcop⟩ := period_data f hf
  have ho : orderOf gamma = threePart f * (2 * cofactor f) := by
    rw [hgamma]
    nlinarith [hprod]
  have ho' : orderOf gamma = (2 * cofactor f) * threePart f := by
    rw [ho]
    ring
  have hord0 : orderOf (gamma ^ threePart f) = 2 * cofactor f := by
    rw [orderOf_pow_of_dvd hd.ne' (ho.symm ▸ dvd_mul_right _ _), ho]
    exact Nat.mul_div_cancel_left _ hd
  have hord3 : orderOf (gamma ^ (2 * cofactor f)) = threePart f := by
    have hpos : 0 < 2 * cofactor f := by positivity
    rw [orderOf_pow_of_dvd hpos.ne' (ho'.symm ▸ dvd_mul_right _ _), ho']
    exact Nat.mul_div_cancel_left _ hpos
  have h0 : Nat.card (Subgroup.zpowers (gamma ^ threePart f)) = 2 * cofactor f :=
    (Nat.card_zpowers _).trans hord0
  have h3 : Nat.card (Subgroup.zpowers (gamma ^ (2 * cofactor f))) = threePart f :=
    (Nat.card_zpowers _).trans hord3
  refine ⟨h0, h3, Subgroup.isComplement'_of_coprime ?_ ?_⟩
  · rw [h0, h3, hcard]
    nlinarith [hprod]
  · simpa only [h0, h3] using hcop

/-- Both lattice factors retain order three under the original cofactor power. -/
theorem weyl_cofactor_order {W : Type*} [Group W] (c : W)
    (hc : orderOf c = 3) (f : ℕ) (hf : 0 < f) :
    orderOf (c ^ cofactor f) = 3 ∧ orderOf ((c⁻¹) ^ cofactor f) = 3 := by
  have hn : Nat.Coprime 3 (cofactor f) :=
    Nat.coprime_ordCompl (by decide : Nat.Prime 3) hf.ne'
  constructor
  · exact (show Nat.Coprime (orderOf c) (cofactor f) by simpa [hc] using hn).orderOf_pow.trans hc
  · have hi : orderOf c⁻¹ = 3 := by simpa only [orderOf_inv] using hc
    exact (show Nat.Coprime (orderOf c⁻¹) (cofactor f) by simpa [hi] using hn).orderOf_pow.trans hi

section RootSpaces
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The literal operator after twisting by the original pair (c*w,1). -/
def twistedExchange (a b : ℚ) (c w : V ≃ₗ[ℚ] V) (z : V × V) : V × V :=
  (a • c (w z.2), -b • w z.1)

theorem twistedExchange_square (a b : ℚ) (c w : V ≃ₗ[ℚ] V)
    (hw : w * w = 1) (hwc : w * c * w = c⁻¹) (z : V × V) :
    twistedExchange a b c w (twistedExchange a b c w z) =
      (-(a * b) • c z.1, -(a * b) • c⁻¹ z.2) := by
  have hww (x : V) : w (w x) = x := by
    simpa only [LinearEquiv.mul_apply, LinearEquiv.coe_one, id_eq] using
      congrArg (fun e : V ≃ₗ[ℚ] V => e x) hw
  have hwcw (x : V) : w (c (w x)) = c⁻¹ x := by
    simpa only [LinearEquiv.mul_apply] using
      congrArg (fun e : V ≃ₗ[ℚ] V => e x) hwc
  apply Prod.ext
  · simp only [twistedExchange, map_smul, hww, smul_smul, mul_neg]
  · simp only [twistedExchange, map_smul, hwcw, smul_smul, neg_mul, mul_comm b a]

theorem scaled_pair_iterate (r : ℚ) (c : V ≃ₗ[ℚ] V) (n : ℕ) (z : V × V) :
    (fun p : V × V => (r • c p.1, r • c⁻¹ p.2))^[n] z =
      (r ^ n • (c ^ n) z.1, r ^ n • ((c⁻¹) ^ n) z.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [map_smul, smul_smul, pow_succ', LinearEquiv.mul_apply]

/-- The displayed F action is a native consequence of the original swap. -/
theorem original_torus_frobenius (a b : ℚ) (c w : V ≃ₗ[ℚ] V)
    (hw : w * w = 1) (hwc : w * c * w = c⁻¹)
    (f : ℕ) (hf : 0 < f) (hab : a * b = 2 ^ threePart f) (z : V × V) :
    (twistedExchange a b c w)^[2 * cofactor f] z =
      (((2 : ℚ) ^ f * (-1) ^ cofactor f) • (c ^ cofactor f) z.1,
       ((2 : ℚ) ^ f * (-1) ^ cofactor f) • ((c⁻¹) ^ cofactor f) z.2) := by
  have hs : (twistedExchange a b c w)^[2] =
      fun p : V × V => (-(a * b) • c p.1, -(a * b) • c⁻¹ p.2) := by
    funext p
    exact twistedExchange_square a b c w hw hwc p
  have hprod := (period_data f hf).2.2.1
  have hscalar : (-(a * b)) ^ cofactor f =
      (2 : ℚ) ^ f * (-1) ^ cofactor f := by
    rw [neg_eq_neg_one_mul, mul_pow, hab, ← pow_mul, hprod, mul_comm]
  rw [Function.iterate_mul, hs, scaled_pair_iterate, hscalar]

end RootSpaces

end Feit.F4EqualOriginalPeriodR34
