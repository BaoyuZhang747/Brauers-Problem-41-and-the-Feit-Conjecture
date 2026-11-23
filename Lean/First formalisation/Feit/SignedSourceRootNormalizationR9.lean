import Feit.RationalFractionalRootsR8

/-! Positive-order representatives retain the sign of the original
denominator. Every source root uses the SAME fixed psi. -/
noncomputable section
namespace Feit.SignedSourceRootNormalizationR9

theorem root_normalize (d : ℤ) (hd : d≠0) :
    SignedComplexRootsR4.root d=
      SignedComplexRootsR4.root (d.natAbs:ℤ)^d.sign := by
  obtain ⟨n,rfl | rfl⟩ := Int.eq_nat_or_neg d
  · have hn : n≠0 := by exact_mod_cast hd
    simp [Int.sign_natCast_of_ne_zero hn]
  · have hn : n≠0 := by intro h; simp [h] at hd
    simp [SignedComplexRootsR4.root_neg,Int.sign_natCast_of_ne_zero hn]

theorem root_power_normalize (d a : ℤ) (hd : d≠0) :
    SignedComplexRootsR4.root d^a=
      SignedComplexRootsR4.root (d.natAbs:ℤ)^(d.sign*a) := by
  rw [root_normalize d hd,←zpow_mul]

variable (L : Type*) [Field L] (p : ℕ)
variable (psi : SourceFiniteFieldConventionR5.Convention L p)

theorem sourceFraction_normalize (d a : ℤ) (hd : d≠0) (hcop : d.natAbs.Coprime p) :
    RationalFractionalRootsR8.sourceFraction L p psi a d hd hcop=
      RationalFractionalRootsR8.sourceFraction L p psi 1 (d.natAbs:ℤ)
        (by exact_mod_cast Int.natAbs_ne_zero.mpr hd)
        (by simpa only [Int.natAbs_natCast] using hcop) ^ (d.sign*a) := by
  apply psi.injective
  apply Subtype.ext
  rw [RationalFractionalRootsR8.sourceFraction_psi,map_zpow]
  change SignedComplexRootsR4.root d^a=
    (psi (RationalFractionalRootsR8.sourceFraction L p psi 1 (d.natAbs:ℤ)
      (by exact_mod_cast Int.natAbs_ne_zero.mpr hd)
      (by simpa only [Int.natAbs_natCast] using hcop))).val^(d.sign*a)
  rw [RationalFractionalRootsR8.sourceFraction_psi,zpow_one]
  exact root_power_normalize d a hd

end Feit.SignedSourceRootNormalizationR9
