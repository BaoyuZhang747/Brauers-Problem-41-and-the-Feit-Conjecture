import Feit.ScalarRootJoinCongruenceR3
import Feit.SourceFiniteFieldConventionR5

/-! The packet congruence from the original scalar lambda. The source
equation lambda^(epsilon*Q)=zeta_k^t is used directly, without choosing a
determinant-equivalent normalized lambda. The whole-unit psi is unchanged. -/

noncomputable section
namespace Feit.FiniteSourceOriginalCosetCongruenceR6
open ScalarRootJoinCongruenceR3 SourceFiniteFieldConventionR5

theorem lcm_eq_mul_div_gcd {k N : ℕ} (hk : 0 < k) (_hN : 0 < N) :
    Nat.lcm k N = N * (k / Nat.gcd k N) := by
  have hg : 0 < Nat.gcd k N := Nat.gcd_pos_of_pos_left N hk
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [Nat.gcd_mul_lcm]
  have he := Nat.mul_div_cancel' (Nat.gcd_dvd_left k N)
  nlinarith

theorem original_scalar_mem_join_iff {k N : ℕ} (hk : 0 < k) (hN : 0 < N)
    (ε t e : ℤ) (hε : ε = 1 ∨ ε = -1) (lam ζ : ℂˣ)
    (hζ : IsPrimitiveRoot ζ k) (hlam : lam ^ (ε * (N : ℤ)) = ζ ^ t) :
    lam ^ e ∈ rootsOfUnity k ℂ ⊔ rootsOfUnity N ℂ ↔
      (Nat.gcd k N : ℤ) ∣ t * e := by
  let v := k / Nat.gcd k N
  have hg : 0 < Nat.gcd k N := Nat.gcd_pos_of_pos_left N hk
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left k N)) hg
  have hk' : (k : ℤ) = (Nat.gcd k N : ℤ) * (v : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left k N)).symm
  have hlcm : (Nat.lcm k N : ℤ) = (N : ℤ) * (v : ℤ) := by
    exact_mod_cast lcm_eq_mul_div_gcd hk hN
  have hsign (x : ℂˣ) : x ^ ε = 1 ↔ x = 1 := by
    rcases hε with rfl | rfl <;> simp
  have hpower : (lam ^ (ε * (N : ℤ))) ^ (e * (v : ℤ)) =
      (lam ^ (e * (Nat.lcm k N : ℤ))) ^ ε := by
    rw [← zpow_mul, ← zpow_mul, hlcm]
    congr 1
    ring
  rw [rootsOfUnity_sup_eq_lcm hk hN, mem_rootsOfUnity, ← zpow_natCast, ← zpow_mul]
  rw [← hsign (lam ^ (e * (Nat.lcm k N : ℤ))), ← hpower, hlam,
    ← zpow_mul, hζ.zpow_eq_one_iff_dvd, hk', ← mul_assoc]
  exact mul_dvd_mul_iff_right (by exact_mod_cast hv.ne' : (v : ℤ) ≠ 0)

theorem original_scalar_mem_join_iff_reduced {k N : ℕ} (hk : 0 < k) (hN : 0 < N)
    (ε t e : ℤ) (hε : ε = 1 ∨ ε = -1) (lam ζ : ℂˣ)
    (hζ : IsPrimitiveRoot ζ k) (hlam : lam ^ (ε * (N : ℤ)) = ζ ^ t) :
    lam ^ e ∈ rootsOfUnity k ℂ ⊔ rootsOfUnity N ℂ ↔
      ((Nat.gcd k N / Nat.gcd (Nat.gcd k N) t.natAbs : ℕ) : ℤ) ∣ e := by
  rw [original_scalar_mem_join_iff hk hN ε t e hε lam ζ hζ hlam,
    reduced_gcd_dvd_iff (Nat.gcd_pos_of_pos_left N hk)]

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) (ψ : Convention L p)

omit F [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L] in
theorem source_pow_eq_one_iff (x : Lˣ) (j : ℕ) : (ψ x).val ^ j = 1 ↔ x ^ j = 1 := by
  constructor
  · intro hx
    apply ψ.injective
    rw [map_pow, map_one]
    exact Subtype.ext hx
  · intro hx
    have he := congrArg (fun y : Lˣ => (ψ y).val) hx
    simpa only [map_pow, map_one, Subgroup.coe_pow, Subgroup.coe_one] using he

include F

theorem source_mem_join_iff (k N : ℕ) (hk : 0 < k) (hN : 0 < N)
    (hkp : k.Coprime p) (hNp : N.Coprime p) (x : Lˣ) :
    x ∈ rootsOfUnity k L ⊔ rootsOfUnity N L ↔
      (ψ x).val ∈ rootsOfUnity k ℂ ⊔ rootsOfUnity N ℂ := by
  constructor
  · intro hx
    obtain ⟨y, hy, z, hz, hprod⟩ := Subgroup.mem_sup.mp hx
    apply Subgroup.mem_sup.mpr
    refine ⟨(ψ y).val, (source_pow_eq_one_iff L p ψ y k).mpr hy,
      (ψ z).val, (source_pow_eq_one_iff L p ψ z N).mpr hz, ?_⟩
    rw [← hprod, map_mul]
    rfl
  · intro hx
    obtain ⟨y, hy, z, hz, hprod⟩ := Subgroup.mem_sup.mp hx
    let yL := (SourceFiniteFieldConventionR5.rootsEquiv F L p ψ k hk hkp).symm ⟨y, hy⟩
    let zL := (SourceFiniteFieldConventionR5.rootsEquiv F L p ψ N hN hNp).symm ⟨z, hz⟩
    have hyL : (ψ yL.val).val = y := congrArg Subtype.val
      ((SourceFiniteFieldConventionR5.rootsEquiv F L p ψ k hk hkp).apply_symm_apply ⟨y, hy⟩)
    have hzL : (ψ zL.val).val = z := congrArg Subtype.val
      ((SourceFiniteFieldConventionR5.rootsEquiv F L p ψ N hN hNp).apply_symm_apply ⟨z, hz⟩)
    apply Subgroup.mem_sup.mpr
    refine ⟨yL.val, yL.property, zL.val, zL.property, ?_⟩
    apply ψ.injective
    apply Subtype.ext
    simpa only [map_mul, Subgroup.coe_mul, hyL, hzL] using hprod

theorem source_original_mem_join_iff (k N : ℕ) (hk : 0 < k) (hN : 0 < N)
    (hkp : k.Coprime p) (hNp : N.Coprime p)
    (ε t e : ℤ) (hε : ε = 1 ∨ ε = -1) (lam : Lˣ)
    (hlam : (ψ lam).val ^ (ε * (N : ℤ)) = primitiveUnit k ^ t) :
    lam ^ e ∈ rootsOfUnity k L ⊔ rootsOfUnity N L ↔
      (Nat.gcd k N : ℤ) ∣ t * e := by
  rw [source_mem_join_iff F L p ψ k N hk hN hkp hNp]
  simp only [map_zpow, Subgroup.coe_zpow]
  exact original_scalar_mem_join_iff hk hN ε t e hε _ _ (primitiveUnit_primitive hk) hlam

theorem source_original_mem_join_iff_reduced (k N : ℕ) (hk : 0 < k) (hN : 0 < N)
    (hkp : k.Coprime p) (hNp : N.Coprime p)
    (ε t e : ℤ) (hε : ε = 1 ∨ ε = -1) (lam : Lˣ)
    (hlam : (ψ lam).val ^ (ε * (N : ℤ)) = primitiveUnit k ^ t) :
    lam ^ e ∈ rootsOfUnity k L ⊔ rootsOfUnity N L ↔
      ((Nat.gcd k N / Nat.gcd (Nat.gcd k N) t.natAbs : ℕ) : ℤ) ∣ e := by
  rw [source_original_mem_join_iff F L p ψ k N hk hN hkp hNp ε t e hε lam hlam,
    reduced_gcd_dvd_iff (Nat.gcd_pos_of_pos_left N hk)]

theorem source_signed_original_mem_join_iff (k : ℕ) (m : ℤ) (hk : 0 < k) (hm : m ≠ 0)
    (hkp : k.Coprime p) (hmp : m.natAbs.Coprime p) (t e : ℤ) (lam : Lˣ)
    (hlam : (ψ lam).val ^ m = primitiveUnit k ^ t) :
    lam ^ e ∈ rootsOfUnity k L ⊔ rootsOfUnity m.natAbs L ↔
      (Nat.gcd k m.natAbs : ℤ) ∣ t * e := by
  have hsign : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ m = ε * (m.natAbs : ℤ) := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨-1, Or.inr rfl, by simp⟩
  obtain ⟨ε, hε, he⟩ := hsign
  apply source_original_mem_join_iff F L p ψ k m.natAbs hk
    (Int.natAbs_pos.mpr hm) hkp hmp ε t e hε lam
  simpa only [← he] using hlam

end Feit.FiniteSourceOriginalCosetCongruenceR6
