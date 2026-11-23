import Feit.ScalarNormalizedBaseChangeR29
import Feit.CyclotomicStandardRoots
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The literal principal B2 normalization in even C2.  The faithful rational
matrix block and the actual permutation operator are structural attachments.
J squared, the period of J inverse times P, and the eighth-root phase are
derived.  No extension, normalized period or coefficient return is an input.
The existing scalar base-change construction retains the same operator. -/
noncomputable section
namespace Feit.EvenC2PrincipalPhaseR40
open ModularCyclicExtension (scalarUnit scalarUnit_commute)

/-- The first displayed rational B2 matrix. -/
def simpleS (q : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![q, 0; 0, -1]

/-- The second displayed rational B2 matrix. -/
def simpleT (q : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![(q-1)/(q+1), 1; 2*q*(q^2+1)/(q+1)^2, q*(q-1)/(q+1)]

/-- The displayed J has square 2q, on the actual two-dimensional block. -/
theorem model_J_square (q : ℚ) (hq : q + 1 ≠ 0) :
    (simpleS q + simpleT q - algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (q-1)) ^ 2 =
      algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (2*q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [simpleS, simpleT, pow_two, Matrix.mul_apply, Fin.sum_univ_succ,
      Algebra.algebraMap_eq_smul_one, Matrix.one_apply] <;> field_simp [hq] <;> ring

/-- Faithfulness transfers this calculation to the SAME commutant block. -/
theorem faithful_J_square {A : Type*} [Ring A] [Algebra ℚ A]
    (q : ℚ) (hq : q + 1 ≠ 0)
    (e : A →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) (he : Function.Injective e)
    (s t : A) (hs : e s = simpleS q) (ht : e t = simpleT q) :
    (s + t - algebraMap ℚ A (q-1)) ^ 2 = algebraMap ℚ A (2*q) := by
  apply he
  simpa only [map_pow, map_sub, map_add, e.commutes, hs, ht] using model_J_square q hq

/-- The quadratic relations alone give the two interchanges by J. -/
theorem J_interchanges {A : Type*} [Ring A] [Algebra ℚ A]
    (q : ℚ) (s t : A)
    (hs : s*s = algebraMap ℚ A (q-1)*s + algebraMap ℚ A q)
    (ht : t*t = algebraMap ℚ A (q-1)*t + algebraMap ℚ A q) :
    (s+t-algebraMap ℚ A (q-1))*s = t*(s+t-algebraMap ℚ A (q-1)) ∧
    (s+t-algebraMap ℚ A (q-1))*t = s*(s+t-algebraMap ℚ A (q-1)) := by
  constructor
  · rw [sub_mul, add_mul, mul_sub, mul_add, hs, ht,
      ← (Algebra.commutes (q-1) t)]
    abel
  · rw [sub_mul, add_mul, mul_sub, mul_add, hs, ht,
      ← (Algebra.commutes (q-1) s)]
    abel

section Operators
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The inverse is constructed from J squared; invertibility is not supplied. -/
def squareUnit (u : Kˣ) (J : Module.End K V)
    (hJ : J*J = algebraMap K (Module.End K V) (u : K)) :
    (Module.End K V)ˣ where
  val := J
  inv := (↑(u⁻¹) : K) • J
  val_inv := by
    rw [mul_smul_comm, hJ]
    change (↑(u⁻¹) : K) • ((u : K) • (1 : Module.End K V)) = 1
    rw [smul_smul, Units.inv_mul, one_smul]
  inv_val := by
    rw [smul_mul_assoc, hJ]
    change (↑(u⁻¹) : K) • ((u : K) • (1 : Module.End K V)) = 1
    rw [smul_smul, Units.inv_mul, one_smul]

/-- The constructed inverse retains the exact square relation. -/
theorem squareUnit_square (u : Kˣ) (J : Module.End K V)
    (hJ : J*J = algebraMap K (Module.End K V) (u : K)) :
    squareUnit u J hJ ^ 2 = scalarUnit u := by
  apply Units.ext
  change J*J = algebraMap K (Module.End K V) (u : K)
  exact hJ

/-- Swapping the actual s and t fixes their prescribed sum J. -/
theorem J_commutes_permutation (u : Kˣ) (s t : Module.End K V) (a : K)
    (hJ : (s+t-algebraMap K (Module.End K V) a) *
      (s+t-algebraMap K (Module.End K V) a) = algebraMap K (Module.End K V) (u : K))
    (P : (Module.End K V)ˣ)
    (hs : (P : Module.End K V)*s = t*(P : Module.End K V))
    (ht : (P : Module.End K V)*t = s*(P : Module.End K V)) :
    Commute (squareUnit u (s+t-algebraMap K (Module.End K V) a) hJ) P := by
  apply Units.ext
  change (s+t-algebraMap K (Module.End K V) a)*(P : Module.End K V) =
    (P : Module.End K V)*(s+t-algebraMap K (Module.End K V) a)
  rw [sub_mul, add_mul, mul_sub, mul_add, hs, ht,
    (Algebra.commutes a (P : Module.End K V))]
  rw [add_comm (s*(P : Module.End K V)) (t*(P : Module.End K V))]

/-- The calculated interchange and P's actual swap force C to commute with s. -/
theorem corrected_commutes_generator (J P : (Module.End K V)ˣ)
    (s t : Module.End K V)
    (hJ : (J : Module.End K V)*s = t*(J : Module.End K V))
    (hP : (P : Module.End K V)*s = t*(P : Module.End K V)) :
    Commute ((J⁻¹*P : (Module.End K V)ˣ) : Module.End K V) s := by
  have hti : (↑(J⁻¹) : Module.End K V)*t = s*(↑(J⁻¹) : Module.End K V) := by
    calc
      _ = ((↑(J⁻¹) : Module.End K V)*t) * ((J : Module.End K V)*↑(J⁻¹)) := by
        rw [Units.mul_inv, mul_one]
      _ = (↑(J⁻¹) : Module.End K V) * (t*(J : Module.End K V)) * ↑(J⁻¹) := by
        simp only [mul_assoc]
      _ = (↑(J⁻¹) : Module.End K V) * ((J : Module.End K V)*s) * ↑(J⁻¹) := by rw [hJ]
      _ = s*(↑(J⁻¹) : Module.End K V) := by rw [Units.inv_mul_cancel_left]
  change ((↑(J⁻¹) : Module.End K V)*(P : Module.End K V))*s =
    s*((↑(J⁻¹) : Module.End K V)*(P : Module.End K V))
  calc
    _ = (↑(J⁻¹) : Module.End K V)*((P : Module.End K V)*s) := mul_assoc _ _ _
    _ = (↑(J⁻¹) : Module.End K V)*(t*(P : Module.End K V)) := by rw [hP]
    _ = ((↑(J⁻¹) : Module.End K V)*t)*(P : Module.End K V) := (mul_assoc _ _ _).symm
    _ = (s*(↑(J⁻¹) : Module.End K V))*(P : Module.End K V) := by rw [hti]
    _ = _ := mul_assoc _ _ _

/-- Hence every element, in particular each primitive idempotent, is fixed. -/
theorem commutes_generated_block (C s t : Module.End K V)
    (hs : Commute C s) (ht : Commute C t)
    (x : Module.End K V) (hx : x ∈ Algebra.adjoin K ({s,t} : Set (Module.End K V))) :
    Commute C x := by
  have hle : Algebra.adjoin K ({s,t} : Set (Module.End K V)) ≤
      Subalgebra.centralizer K ({C} : Set (Module.End K V)) := by
    apply Algebra.adjoin_le_iff.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact (Subalgebra.mem_centralizer_iff K).mpr (by intro y hy; simpa only [Set.mem_singleton_iff.mp hy] using hs.eq)
    · have hz' : z = t := Set.mem_singleton_iff.mp hz
      subst z
      exact (Subalgebra.mem_centralizer_iff K).mpr (by intro y hy; simpa only [Set.mem_singleton_iff.mp hy] using ht.eq)
  exact (Subalgebra.mem_centralizer_iff K).mp (hle hx) C (Set.mem_singleton C)

/-- The original period of P and the calculated square of J give C's defect. -/
theorem corrected_period (J P : (Module.End K V)ˣ) (u : Kˣ) (f : ℕ)
    (hJ : J ^ 2 = scalarUnit u) (hcomm : Commute J P) (hP : P ^ (2*f) = 1) :
    (J⁻¹*P) ^ (2*f) = scalarUnit ((u^f)⁻¹) := by
  rw [hcomm.inv_left.mul_pow, inv_pow, hP, mul_one, pow_mul, hJ,
    ← map_pow, ← map_inv]

/-- The SAME rational operator C implements the original automorphism. -/
theorem corrected_covariance {G : Type*} [Group G]
    (rho : Representation K G V) (a : MulAut G) (J P : (Module.End K V)ˣ)
    (hJ : ∀ g, Commute J (rho.asGroupHom g))
    (hP : ∀ g, P * rho.asGroupHom g * P⁻¹ = rho.asGroupHom (a g)) (g : G) :
    (J⁻¹*P) * rho.asGroupHom g * (J⁻¹*P)⁻¹ = rho.asGroupHom (a g) := by
  rw [mul_inv_rev, inv_inv]
  calc
    _ = J⁻¹ * (P * rho.asGroupHom g * P⁻¹) * J := by simp only [mul_assoc]
    _ = J⁻¹ * rho.asGroupHom (a g) * J := by rw [hP]
    _ = rho.asGroupHom (a g) := (hJ (a g)).inv_mul_cancel
end Operators

section Phase
variable {Ω : Type*} [Field Ω] [CharZero Ω]

private theorem one_sub_ne_zero (i : Ω) (hi : i^2 = -1) : 1-i ≠ 0 := by
  intro h
  have hi1 : i = 1 := (sub_eq_zero.mp h).symm
  rw [hi1] at hi
  norm_num at hi

/-- This is b=(1-i)^(f+1) a for the prescribed a=zeta8^(f+1). -/
def normalizingPhase (i : Ω) (hi : i^2 = -1) (zeta : Ωˣ) (f : ℕ) : Ωˣ :=
  (Units.mk0 (1-i) (one_sub_ne_zero i hi) * zeta) ^ (f+1)

/-- The scalar period and the lower fourth-root coordinate are calculated. -/
theorem phase_powers (i : Ω) (hi : i^2 = -1) (zeta : Ωˣ)
    (hz : (zeta : Ω)^2 = i) (f : ℕ) :
    (normalizingPhase i hi zeta f : Ω) ^ (2*f) = (2 * (2 : Ω)^f)^f ∧
    ((zeta : Ω)^(f+1))^(2*f) = i^(f*(f+1)) := by
  have hi3 : i^3 = -i := by rw [pow_succ, hi]; ring
  have hbase : ((1-i)*(zeta : Ω))^2 = 2 := by
    rw [mul_pow, hz]
    calc
      (1-i)^2*i = i-2*i^2+i^3 := by ring
      _ = 2 := by rw [hi, hi3]; ring
  constructor
  · change (((1-i)*(zeta : Ω))^(f+1))^(2*f) = _
    calc
      _ = (((1-i)*(zeta : Ω))^2)^((f+1)*f) := by
        rw [← pow_mul, ← pow_mul]; congr 1 <;> ring
      _ = (2 : Ω)^((f+1)*f) := by rw [hbase]
      _ = (2 * (2 : Ω)^f)^f := by rw [pow_mul, pow_succ']
  · calc
      _ = ((zeta : Ω)^2)^(f*(f+1)) := by
        rw [← pow_mul, ← pow_mul]; congr 1 <;> ring
      _ = i^(f*(f+1)) := by rw [hz]

/-- Fixing i removes precisely the Q(i) factor, on the SAME scalar. -/
theorem phase_ratio (i : Ω) (hi : i^2 = -1) (zeta : Ωˣ) (f : ℕ)
    (sigma : Ω ≃+* Ω) (hfix : sigma i = i) :
    sigma (normalizingPhase i hi zeta f : Ω) / (normalizingPhase i hi zeta f : Ω) =
      sigma ((zeta : Ω)^(f+1)) / (zeta : Ω)^(f+1) := by
  change sigma (((1-i)*(zeta : Ω))^(f+1)) / (((1-i)*(zeta : Ω))^(f+1)) = _
  simp only [mul_pow, map_mul, map_pow, map_sub, map_one, hfix]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (one_sub_ne_zero i hi))
end Phase

section Normalization
open scoped TensorProduct
variable {Ω V : Type*} [Field Ω] [CharZero Ω] [Algebra ℚ Ω]
  [AddCommGroup V] [Module ℚ V]

/-- Normalization of the SAME C=J inverse times P has its required period. -/
theorem normalized_period (f : ℕ) (i : Ω) (hi : i^2 = -1) (zeta : Ωˣ)
    (hz : (zeta : Ω)^2 = i) (J P : (Module.End ℚ V)ˣ) (u : ℚˣ)
    (hu : (u : ℚ) = 2 * (2 : ℚ)^f)
    (hJ : J^2 = scalarUnit u) (hcomm : Commute J P) (hP : P^(2*f) = 1) :
    ScalarNormalizedBaseChangeR29.normalized (normalizingPhase i hi zeta f) (J⁻¹*P) ^
      (2*f) = 1 := by
  apply ScalarNormalizedBaseChangeR29.normalized_period
    (normalizingPhase i hi zeta f) (J⁻¹*P) (u^f) (2*f)
  · exact corrected_period J P u f hJ hcomm hP
  · apply Units.ext
    change (normalizingPhase i hi zeta f : Ω)^(2*f) = algebraMap ℚ Ω ((u : ℚ)^f)
    rw [(phase_powers i hi zeta hz f).1, hu]
    simp only [map_pow, map_mul, map_ofNat]

/-- The inherited coefficient action gives the prescribed a_v ratio on D. -/
theorem coefficient_normalized (f : ℕ) (i : Ω) (hi : i^2 = -1) (zeta : Ωˣ)
    (C : (Module.End ℚ V)ˣ) (sigma : Ω ≃ₐ[ℚ] Ω) (hfix : sigma i = i)
    (x : Ω ⊗[ℚ] V) :
    ScalarNormalizedBaseChangeR29.coefficientEquiv sigma
      ((ScalarNormalizedBaseChangeR29.normalized (normalizingPhase i hi zeta f) C).val x) =
    (sigma ((zeta : Ω)^(f+1)) / (zeta : Ω)^(f+1)) •
      (ScalarNormalizedBaseChangeR29.normalized (normalizingPhase i hi zeta f) C).val
        (ScalarNormalizedBaseChangeR29.coefficientEquiv sigma x) := by
  rw [ScalarNormalizedBaseChangeR29.coefficientEquiv_normalized]
  exact congrArg (fun z : Ω => z • (ScalarNormalizedBaseChangeR29.normalized (normalizingPhase i hi zeta f) C).val (ScalarNormalizedBaseChangeR29.coefficientEquiv sigma x)) (phase_ratio i hi zeta f sigma.toRingEquiv hfix)
end Normalization

/-- The literal exponential roots give zeta8 squared=i and the SAME complex i. -/
theorem literal_root_coordinates :
    CanonicalCyclicExtension.primitiveRoot 8 ^ 2 = CanonicalCyclicExtension.primitiveRoot 4 ∧
    CanonicalCyclicExtension.primitiveRoot 4 ^ 2 = -1 ∧
    (CanonicalCyclicExtension.primitiveRoot 4 : ℂ) = Complex.I := by
  have hI : (CanonicalCyclicExtension.primitiveRoot 4 : ℂ) = Complex.I := by
    change Complex.exp (2 * Real.pi * Complex.I / 4) = Complex.I
    rw [show (2 * Real.pi * Complex.I / 4 : ℂ) = Real.pi / 2 * Complex.I by ring]
    exact Complex.exp_pi_div_two_mul_I
  refine ⟨CanonicalCyclicExtension.primitiveRoot_mul_pow_right 4 2, ?_, hI⟩
  apply Subtype.ext
  change (CanonicalCyclicExtension.primitiveRoot 4 : ℂ)^2 = -1
  rw [hI, Complex.I_sq]

end Feit.EvenC2PrincipalPhaseR40
