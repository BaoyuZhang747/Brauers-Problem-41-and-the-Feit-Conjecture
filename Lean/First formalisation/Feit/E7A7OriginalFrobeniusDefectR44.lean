import Feit.CyclicComplexPairingR3

/-! The two actual A7 Frobenius defects before evaluating central signs.
The original element s and involution z=s², the ordinary q-power torus action,
and the same longest representative n0 give both forms. Their opposite signs
are then arithmetic consequences, not separate sign hypotheses. This file
does not identify an abstract element with the root-datum representative. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A7OriginalFrobeniusDefectR44

variable {G : Type*} [Group G]

/-- Split Frobenius, evaluated on the original torus element. -/
theorem split_defect (F : G →* G) (s z : G) (q : ℕ) (hq : Odd q)
    (hs : s ^ 2 = z) (hF : F s = s ^ q) :
    F s = s * z ^ ((q - 1) / 2) := by
  obtain ⟨k, hk⟩ := hq
  have hqk : q = 2 * k + 1 := by omega
  have hdiv : (q - 1) / 2 = k := by omega
  have hc : Commute s (z ^ k) := by
    rw [← hs, ← pow_mul]
    exact Commute.self_pow _ _
  rw [hF, hdiv, hqk, pow_add, pow_one, pow_mul, hs]
  exact hc.eq.symm

/-- The actual longest representative changes the same split Frobenius to
its unitary form; its conjugation action on s is the original inversion. -/
theorem unitary_defect (F : G →* G) (s z n0 : G) (q : ℕ) (hq : Odd q)
    (hs : s ^ 2 = z) (hz : z ^ 2 = 1) (hF : F s = s ^ q)
    (hn0 : n0 * s * n0⁻¹ = s⁻¹) :
    n0 * F s * n0⁻¹ = s * z ^ ((q + 1) / 2) := by
  have hsq : s ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hs, hz]
  have hsInv : s⁻¹ = s * z := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hs]
    calc
      s * (s * s ^ 2) = s ^ 4 := by group
      _ = 1 := hsq
  have hzInv : z⁻¹ = z := by
    apply inv_eq_of_mul_eq_one_right
    simpa only [pow_two] using hz
  have hscomm : Commute s (z ^ ((q - 1) / 2)) := by
    rw [← hs, ← pow_mul]
    exact Commute.self_pow _ _
  have hconj : n0 * s ^ q * n0⁻¹ = (s ^ q)⁻¹ := by
    calc
      n0 * s ^ q * n0⁻¹ = (n0 * s * n0⁻¹) ^ q := by
        simpa only [MulAut.conj_apply] using (map_pow (MulAut.conj n0) s q)
      _ = (s ^ q)⁻¹ := by rw [hn0, inv_pow]
  rw [hF, hconj]
  have hsplit : s ^ q = s * z ^ ((q - 1) / 2) :=
    (hF.symm.trans (split_defect F s z q hq hs hF))
  have hhalf : (q + 1) / 2 = (q - 1) / 2 + 1 := by
    obtain ⟨k, hk⟩ := hq
    omega
  rw [hsplit, mul_inv_rev, ← inv_pow, hzInv, hsInv, hhalf, pow_succ]
  calc
    z ^ ((q - 1) / 2) * (s * z) = (z ^ ((q - 1) / 2) * s) * z :=
      (mul_assoc _ _ _).symm
    _ = (s * z ^ ((q - 1) / 2)) * z := by rw [hscomm.eq]
    _ = s * (z ^ ((q - 1) / 2) * z) := mul_assoc _ _ _

/-- The two original exponents differ by one, so exactly one form has the
positive central sign. -/
theorem signs_opposite (q : ℕ) (hq : Odd q) :
    (-1 : ℂ) ^ ((q + 1) / 2) = -((-1 : ℂ) ^ ((q - 1) / 2)) := by
  have hhalf : (q + 1) / 2 = (q - 1) / 2 + 1 := by
    obtain ⟨k, hk⟩ := hq
    omega
  rw [hhalf, pow_succ]
  ring

end Feit.E7A7OriginalFrobeniusDefectR44
