import Feit.ScalarCosetCoefficientR3
import Feit.PrimitivePowerValueFieldR3

/-! Actual complex root subgroups and signed scalar-coset congruences.
The join is constructed as the lcm root subgroup; its membership condition
for a chosen exponential root reduces to the source gcd congruence. These
are scalar-support statements, with no irreducible-character packet or
individual constituent field identification. -/

noncomputable section
namespace Feit.ScalarRootJoinCongruenceR3

/-- The actual canonical exponential root as a complex unit. -/
def primitiveUnit (n : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / n)) (Complex.exp_ne_zero _)

theorem primitiveUnit_primitive {n : ℕ} (hn : 0 < n) :
    IsPrimitiveRoot (primitiveUnit n) n :=
  IsPrimitiveRoot.coe_units_iff.mp (Complex.isPrimitiveRoot_exp n hn.ne')

theorem rootsOfUnity_sup_eq_lcm {k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q) :
    rootsOfUnity k ℂ ⊔ rootsOfUnity Q ℂ = rootsOfUnity (Nat.lcm k Q) ℂ := by
  let : NeZero (Nat.lcm k Q) := ⟨(Nat.lcm_pos hk hQ).ne'⟩
  apply le_antisymm
  · exact sup_le (rootsOfUnity_le_of_dvd (Nat.dvd_lcm_left k Q))
      (rootsOfUnity_le_of_dvd (Nat.dvd_lcm_right k Q))
  · let a := primitiveUnit k
    let b := primitiveUnit Q
    let z := a ^ (k / Nat.factorizationLCMLeft k Q) *
      b ^ (Q / Nat.factorizationLCMRight k Q)
    have ha : IsPrimitiveRoot a k := primitiveUnit_primitive hk
    have hb : IsPrimitiveRoot b Q := primitiveUnit_primitive hQ
    have hz : IsPrimitiveRoot z (Nat.lcm k Q) := ha.pow_mul_pow_lcm hb hk.ne' hQ.ne'
    have hzm : z ∈ rootsOfUnity k ℂ ⊔ rootsOfUnity Q ℂ :=
      Subgroup.mul_mem_sup ((rootsOfUnity k ℂ).pow_mem ha.mem_rootsOfUnity _)
        ((rootsOfUnity Q ℂ).pow_mem hb.mem_rootsOfUnity _)
    intro x hx
    have hx' : (x : ℂ) ^ Nat.lcm k Q = 1 := by
      exact congrArg Units.val (show x ^ Nat.lcm k Q = 1 from hx)
    have hz' : IsPrimitiveRoot (z : ℂ) (Nat.lcm k Q) := IsPrimitiveRoot.coe_units_iff.mpr hz
    obtain ⟨j, _, hj⟩ := hz'.eq_pow_of_pow_eq_one hx'
    have he : z ^ j = x := Units.ext hj
    rw [← he]
    exact (rootsOfUnity k ℂ ⊔ rootsOfUnity Q ℂ).pow_mem hzm j

/-- This is an actual subgroup membership test for every signed exponent. -/
theorem primitive_zpow_mem_join_iff {k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q)
    {z : ℂˣ} (hz : IsPrimitiveRoot z (k * Q)) (e : ℤ) :
    z ^ e ∈ rootsOfUnity k ℂ ⊔ rootsOfUnity Q ℂ ↔ (Nat.gcd k Q : ℤ) ∣ e := by
  rw [rootsOfUnity_sup_eq_lcm hk hQ, mem_rootsOfUnity, ← zpow_natCast,
    ← zpow_mul, hz.zpow_eq_one_iff_dvd]
  have he : ((k * Q : ℕ) : ℤ) = (Nat.gcd k Q : ℤ) * (Nat.lcm k Q : ℤ) := by
    exact_mod_cast (Nat.gcd_mul_lcm k Q).symm
  rw [he]
  exact mul_dvd_mul_iff_right (by
    exact_mod_cast (Nat.lcm_pos hk hQ).ne' : (Nat.lcm k Q : ℤ) ≠ 0)

/-- Exact reduction of signed divisibility, including b=0 and negative b. -/
theorem reduced_gcd_dvd_iff {h : ℕ} (hh : 0 < h) (b t : ℤ) :
    (h : ℤ) ∣ b * t ↔ ((h / Nat.gcd h b.natAbs : ℕ) : ℤ) ∣ t := by
  let z := primitiveUnit h
  have hz : IsPrimitiveRoot (z : ℂ) h :=
    IsPrimitiveRoot.coe_units_iff.mpr (primitiveUnit_primitive hh)
  have hzb := PrimitivePowerValueFieldR3.primitive_zpow hh hz b
  rw [← hz.zpow_eq_one_iff_dvd, zpow_mul, hzb.zpow_eq_one_iff_dvd]

/-- The source's literal signed exponential choice. -/
def chosenRoot (k Q : ℕ) (ε b : ℤ) : ℂˣ := primitiveUnit (k * Q) ^ (ε * b)

theorem chosenRoot_value (k Q : ℕ) (ε b : ℤ) :
    (chosenRoot k Q ε b : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ε * b / (k * Q)) := by
  rw [chosenRoot, Units.val_zpow_eq_zpow_val]
  change Complex.exp (2 * Real.pi * Complex.I / (k * Q : ℕ)) ^ (ε * b) = _
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem chosenRoot_mem_join_iff {k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q)
    (ε b t : ℤ) (hε : ε = 1 ∨ ε = -1) :
    chosenRoot k Q ε b ^ t ∈ rootsOfUnity k ℂ ⊔ rootsOfUnity Q ℂ ↔
      (Nat.gcd k Q : ℤ) ∣ b * t := by
  rw [chosenRoot, ← zpow_mul,
    primitive_zpow_mem_join_iff hk hQ (primitiveUnit_primitive (Nat.mul_pos hk hQ))]
  rcases hε with rfl | rfl <;> simp

theorem chosenRoot_mem_join_iff_reduced {k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q)
    (ε b t : ℤ) (hε : ε = 1 ∨ ε = -1) :
    chosenRoot k Q ε b ^ t ∈ rootsOfUnity k ℂ ⊔ rootsOfUnity Q ℂ ↔
      ((Nat.gcd k Q / Nat.gcd (Nat.gcd k Q) b.natAbs : ℕ) : ℤ) ∣ t := by
  rw [chosenRoot_mem_join_iff hk hQ ε b t hε,
    reduced_gcd_dvd_iff (Nat.gcd_pos_of_pos_left Q hk)]

/-- The actual scalar-coset coefficient transport has the exact source
congruence. The power action is about the one actual chosen complex unit. -/
theorem coefficient_translate_iff {k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q)
    (ε b u : ℤ) (hε : ε = 1 ∨ ε = -1) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hu : ScalarCosetCoefficientR3.coefficient σ (chosenRoot k Q ε b) =
      chosenRoot k Q ε b ^ u) :
    (∃ c : rootsOfUnity Q ℂ,
      ScalarCosetStabilizerR3.rootSupport k (c.val * chosenRoot k Q ε b) =
        ScalarCosetCoefficientR3.coefficient σ ''
          ScalarCosetStabilizerR3.rootSupport k (chosenRoot k Q ε b)) ↔
      ((Nat.gcd k Q / Nat.gcd (Nat.gcd k Q) b.natAbs : ℕ) : ℤ) ∣ u - 1 := by
  rw [ScalarCosetCoefficientR3.scalar_translate_image_power_iff _ k Q _ u hu]
  exact chosenRoot_mem_join_iff_reduced hk hQ ε b (u-1) hε

end Feit.ScalarRootJoinCongruenceR3
