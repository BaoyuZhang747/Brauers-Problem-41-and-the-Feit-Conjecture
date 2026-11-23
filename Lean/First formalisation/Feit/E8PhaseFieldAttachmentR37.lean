import Feit.CyclotomicStandardRoots
import Feit.FaithfulCyclicCharacterExtensionR12
import Feit.E8UnipotentPhaseGlobalR37

/-! The E8 phase is selected once before the upper and lower constructions.
The square-root input below is the published standard-exponential Gauss
evaluation, not field containment or a character-return assertion. -/
noncomputable section
namespace Feit.E8PhaseFieldAttachmentR37

/-- Lift the actual prescribed phase to a primitive root of the full period. -/
theorem compatible_phase (t f : ℕ) (ht : 0 < t) (hf : 0 < f)
    (xi : ℂˣ) (hxi : IsPrimitiveRoot (xi : ℂ) t) :
    ∃ alpha : cyclotomicClosureˣ, IsPrimitiveRoot alpha (t * f) ∧
      (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ f = xi := by
  letI : NeZero t := ⟨ht.ne'⟩
  letI : NeZero (t * f) := ⟨(Nat.mul_pos ht hf).ne'⟩
  let xi0 : cyclotomicClosure := ⟨xi,
    cyclotomicField_le_closure ht (mem_cyclotomicField_of_pow_eq_one hxi.pow_eq_one)⟩
  have hxi0 : xi0 ≠ 0 := by
    intro he
    exact xi.ne_zero (congrArg (fun x : cyclotomicClosure => (x : ℂ)) he)
  let xiU : cyclotomicClosureˣ := Units.mk0 xi0 hxi0
  have hxiU : IsPrimitiveRoot xiU t := IsPrimitiveRoot.coe_units_iff.mp
    (hxi.of_map_of_injective (f := cyclotomicClosure.subtype) Subtype.val_injective)
  have hz0 := CanonicalCyclicExtension.primitiveRoot_isPrimitive (t * f)
  let z : cyclotomicClosureˣ := Units.mk0
    (CanonicalCyclicExtension.primitiveRoot (t * f)) (hz0.ne_zero (Nat.mul_pos ht hf).ne')
  have hz : IsPrimitiveRoot z (t * f) := IsPrimitiveRoot.coe_units_iff.mp hz0
  have hzf : IsPrimitiveRoot (z ^ f) t :=
    hz.pow (Nat.mul_pos ht hf) (Nat.mul_comm t f)
  obtain ⟨j, _, hj, he⟩ := hzf.isPrimitiveRoot_iff'.mp hxiU
  obtain ⟨k, hk, hkj⟩ := FaithfulCyclicCharacterExtensionR12.coprime_lift
    (show t ∣ t * f from dvd_mul_right t f) j hj
  have hpower : (z ^ k) ^ f = xiU := by
    rw [pow_right_comm]
    apply Eq.trans _ he
    apply (hzf.isOfFinOrder ht.ne').pow_eq_pow_iff_modEq.mpr
    simpa only [← hzf.eq_orderOf] using hkj
  refine ⟨z ^ k, hz.pow_of_coprime k hk, ?_⟩
  rw [← map_pow, hpower]
  apply Units.ext
  rfl

/-- Finite field closure converts the precise standard-root evaluation to
membership of the same positive square root. The original application is odd prime p. -/
theorem positive_sqrt_mem_of_standard_evaluation (p : ℕ) [NeZero p]
    (heval : let b : ℂ := (2 : ℂ)⁻¹ * ((Finset.Icc 1 (p - 1)).sum
        (fun j => ((CanonicalCyclicExtension.primitiveRoot p : cyclotomicClosure) : ℂ) ^ (j ^ 2)))
      2 * b + 1 = (Real.sqrt p : ℂ) ∨ 2 * b + 1 = Complex.I * (Real.sqrt p : ℂ)) :
    (Real.sqrt p : ℂ) ∈ cyclotomicField (4 * p) := by
  let b : ℂ := (2 : ℂ)⁻¹ * ((Finset.Icc 1 (p - 1)).sum
    (fun j => ((CanonicalCyclicExtension.primitiveRoot p : cyclotomicClosure) : ℂ) ^ (j ^ 2)))
  have hz : ((CanonicalCyclicExtension.primitiveRoot p : cyclotomicClosure) : ℂ) ∈
      cyclotomicField p := by
    exact mem_cyclotomicField_of_pow_eq_one
      ((Complex.isPrimitiveRoot_exp p (NeZero.ne p)).pow_eq_one)
  have hb : b ∈ cyclotomicField p :=
    (cyclotomicField p).mul_mem ((cyclotomicField p).inv_mem ((cyclotomicField p).natCast_mem 2))
      ((cyclotomicField p).sum_mem (fun j _ => pow_mem hz (j ^ 2)))
  have hv : 2 * b + 1 ∈ cyclotomicField (4 * p) :=
    cyclotomicField_le_of_dvd (dvd_mul_left p 4)
      ((cyclotomicField p).add_mem
        ((cyclotomicField p).mul_mem ((cyclotomicField p).natCast_mem 2) hb)
        (cyclotomicField p).one_mem)
  rcases heval with he | he
  · exact he ▸ hv
  · have hi : Complex.I ∈ cyclotomicField (4 * p) :=
      cyclotomicField_le_of_dvd (dvd_mul_right 4 p)
        (mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one)
    have hh := (cyclotomicField (4 * p)).mul_mem
      ((cyclotomicField (4 * p)).neg_mem hi) hv
    rw [he] at hh
    simpa only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] using hh

/-- The integral exponent is retained, including negative exponents. -/
theorem half_power_in_field (p : ℕ) (hp : 0 < p)
    (K : IntermediateField ℚ ℂ) (hsqrt : (Real.sqrt p : ℂ) ∈ K) (a : ℤ) :
    ∃ r : K, r ≠ 0 ∧
      (r : ℂ) = ((p : ℝ) ^ ((a : ℝ) / 2) : ℝ) ∧
      ∀ f : ℕ, ((((p : ℝ) ^ f) ^ ((a : ℝ) / 2) : ℝ) : ℂ) = (r : ℂ) ^ f := by
  let r : K := ⟨(Real.sqrt p : ℂ) ^ a, zpow_mem hsqrt a⟩
  have hs : (Real.sqrt p : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hp)).ne'
  have hr : r ≠ 0 := by
    intro he
    exact (zpow_ne_zero a hs) (congrArg (fun x : K => (x : ℂ)) he)
  have hhalf : (Real.sqrt p : ℝ) ^ a = (p : ℝ) ^ ((a : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_intCast (Nat.cast_nonneg p)]
    congr 1
    ring
  have hrC : (r : ℂ) = ((p : ℝ) ^ ((a : ℝ) / 2) : ℝ) := by
    change (Real.sqrt p : ℂ) ^ a = _
    rw [← Complex.ofReal_zpow, hhalf]
  refine ⟨r, hr, hrC, ?_⟩
  intro f
  rw [hrC, ← Complex.ofReal_pow]
  congr 1
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm,
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]

/-- The two quadratic fields in the original character table are contained
in the same lower field, including the four principal-series exceptions. -/
theorem quadratic_subfields (p f : ℕ) (K : IntermediateField ℚ ℂ)
    (hsqrt : (Real.sqrt p : ℂ) ∈ K) (hI : Complex.I ∈ K) :
    IntermediateField.adjoin ℚ {((Real.sqrt ((p : ℝ) ^ f) : ℝ) : ℂ)} ≤ K ∧
      IntermediateField.adjoin ℚ {Complex.I * ((Real.sqrt ((p : ℝ) ^ f) : ℝ) : ℂ)} ≤ K := by
  have hsqrtq : Real.sqrt ((p : ℝ) ^ f) = (Real.sqrt (p : ℝ)) ^ f := by
    simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p),
      ← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    congr 1
    ring
  have hq : ((Real.sqrt ((p : ℝ) ^ f) : ℝ) : ℂ) ∈ K := by
    rw [hsqrtq, Complex.ofReal_pow]
    exact pow_mem hsqrt f
  constructor
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact hq
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact K.mul_mem hI hq

end Feit.E8PhaseFieldAttachmentR37
