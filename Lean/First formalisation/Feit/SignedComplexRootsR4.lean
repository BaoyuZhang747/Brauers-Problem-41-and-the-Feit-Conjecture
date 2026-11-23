import Feit.CyclicComplexPairingR3

/-! Signed exponential roots. The denominator is the integer itself,
so an odd unitary level retains its negative orientation. -/

noncomputable section
namespace Feit.SignedComplexRootsR4

def root (m : ℤ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / m)) (Complex.exp_ne_zero _)

@[simp] theorem root_nat (n : ℕ) : root (n : ℤ) = CyclicComplexPairingR3.complexRoot n := by
  apply Units.ext
  simp only [root, CyclicComplexPairingR3.complexRoot, Units.val_mk0, Int.cast_natCast]

theorem root_neg (m : ℤ) : root (-m) = (root m)⁻¹ := by
  apply Units.ext
  simp only [root, Units.val_mk0, Units.val_inv_eq_inv_val, Int.cast_neg,
    div_neg, Complex.exp_neg]

theorem primitive (m : ℤ) (hm : m ≠ 0) : IsPrimitiveRoot (root m) m.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa only [root_nat, Int.natAbs_natCast] using
      CyclicComplexPairingR3.complexRoot_primitive n (by exact_mod_cast hm)
  · have hn : n ≠ 0 := by intro h; simp [h] at hm
    simpa only [root_neg, root_nat, Int.natAbs_neg, Int.natAbs_natCast] using
      (CyclicComplexPairingR3.complexRoot_primitive n hn).inv

theorem order (m : ℤ) (hm : m ≠ 0) : orderOf (root m) = m.natAbs :=
  (primitive m hm).eq_orderOf.symm

theorem root_pow_natAbs (m : ℤ) (hm : m ≠ 0) : root m ^ m.natAbs = 1 :=
  (primitive m hm).pow_eq_one

def rootElement (m : ℤ) (hm : m ≠ 0) : rootsOfUnity m.natAbs ℂ :=
  ⟨root m, root_pow_natAbs m hm⟩

@[simp] theorem rootElement_val (m : ℤ) (hm : m ≠ 0) :
    (rootElement m hm).val = root m := rfl

theorem rootElement_generates (m : ℤ) (hm : m ≠ 0) :
    ∀ z, z ∈ Subgroup.zpowers (rootElement m hm) := by
  let : NeZero m.natAbs := ⟨Int.natAbs_ne_zero.mpr hm⟩
  intro z
  have hz : z.val ∈ Subgroup.zpowers (root m) := by
    rw [(primitive m hm).zpowers_eq]
    exact z.property
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hz
  exact Subgroup.mem_zpowers_iff.mpr ⟨j, Subtype.ext hj⟩

theorem root_zpow_quotient (m d : ℤ) (hm : m ≠ 0) (hd : d ≠ 0) (hdiv : d ∣ m) :
    root m ^ (m / d) = root d := by
  apply Units.ext
  simp only [Units.val_zpow_eq_zpow_val, root, Units.val_mk0]
  rw [← Complex.exp_int_mul, Int.cast_div_charZero hdiv]
  congr 1
  have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hd' : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
  field_simp

end Feit.SignedComplexRootsR4
