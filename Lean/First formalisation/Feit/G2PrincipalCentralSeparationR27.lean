import Feit.G2PrincipalScalarCharactersR26

/-! A central element of the SAME canonical G2 Hecke algebra separates its
two scalar pairs and two actual matrix evaluations. Explicit polynomial
expressions in that element isolate these four classes; no splitting,
classification or desired projector is an input. -/
noncomputable section
namespace Feit.G2PrincipalCentralSeparationR27
open Feit.G2PrincipalHeckeEvaluationR26 Feit.G2PrincipalHeckeSwapR26
open Feit.G2PrincipalScalarCharactersR26 Feit.G2PrincipalHeckeMatricesR26

def centralElement (q : ℚ) : Hecke q :=
  gen q 0 * gen q 1 + gen q 1 * gen q 0 - (q - 1) • (gen q 0 + gen q 1)

theorem generator_quadratic (q : ℚ) (i : Fin 2) :
    gen q i * gen q i = (q - 1) • gen q i + q • (1 : Hecke q) := by
  simpa only [Algebra.smul_def, map_sub, map_one, mul_one] using
    CoxeterHeckePresentationR2.generator_sq ℚ CoxeterMatrix.G₂ (fun _ => q) i

theorem quadratic_central_commutes {H : Type*} [Ring H] [Algebra ℚ H]
    (q : ℚ) (a b : H) (ha : a * a = (q - 1) • a + q • (1 : H)) :
    (a * b + b * a - (q - 1) • (a + b)) * a =
      a * (a * b + b * a - (q - 1) • (a + b)) := by
  have hleft : b * (a * a) = (q - 1) • (b * a) + q • b := by
    rw [ha]
    simp only [mul_add, Algebra.mul_smul_comm, mul_one]
  have hright : a * (a * b) = (q - 1) • (a * b) + q • b := by
    rw [← mul_assoc, ha]
    simp only [add_mul, Algebra.smul_mul_assoc, one_mul]
  simp only [sub_mul, add_mul, mul_sub, mul_add, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, mul_assoc, smul_add]
  rw [hleft, hright]
  abel

theorem centralElement_commutes_generator (q : ℚ) (i : Fin 2) :
    centralElement q * gen q i = gen q i * centralElement q := by
  fin_cases i
  · exact quadratic_central_commutes q _ _ (generator_quadratic q 0)
  · change centralElement q * gen q 1 = gen q 1 * centralElement q
    have he : gen q 1 * gen q 0 + gen q 0 * gen q 1 -
        (q - 1) • (gen q 1 + gen q 0) = centralElement q := by
      simp only [centralElement, smul_add]
      abel
    simpa only [he] using
      quadratic_central_commutes q (gen q 1) (gen q 0) (generator_quadratic q 1)

theorem centralElement_commutes (q : ℚ) (h : Hecke q) :
    centralElement q * h = h * centralElement q := by
  refine CoxeterHeckePresentationR2.generator_induction ℚ CoxeterMatrix.G₂ (fun _ => q)
    (P := fun x => centralElement q * x = x * centralElement q) ?_ ?_ ?_ ?_ h
  · intro r
    exact (Algebra.commutes r (centralElement q)).symm
  · exact centralElement_commutes_generator q
  · intro a b ha hb
    simp only [mul_add, add_mul, ha, hb]
  · intro a b ha hb
    calc
      centralElement q * (a * b) = (centralElement q * a) * b := (mul_assoc _ _ _).symm
      _ = (a * centralElement q) * b := by rw [ha]
      _ = a * (centralElement q * b) := mul_assoc _ _ _
      _ = a * (b * centralElement q) := by rw [hb]
      _ = (a * b) * centralElement q := (mul_assoc _ _ _).symm

def classValue (q : ℚ) : Fin 4 → ℚ :=
  ![2 * q, -(q ^ 2 + 1), q - (q - 1) ^ 2, -q - (q - 1) ^ 2]

theorem character_centralElement (q : ℚ) (a b : Bool) :
    character q a b (centralElement q) = classValue q (if a = b then 0 else 1) := by
  simp only [centralElement, map_sub, map_add, map_mul, map_smul,
    character_zero, character_one, smul_eq_mul]
  cases a <;> cases b <;> norm_num [classValue, signValue] <;> ring

theorem evaluation_centralElement (q ε : ℚ) (hq : q + 1 ≠ 0)
    (hε : ε = 1 ∨ ε = -1) :
    evaluation q ε hq hε (centralElement q) =
      algebraMap ℚ Mat (ε * q - (q - 1) ^ 2) := by
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [centralElement, map_sub, map_add, map_mul, map_smul, evaluation_generator]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [images, A, B, a, d, lower, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;>
    field_simp [hq] <;> ring

theorem classValue_injective (q : ℚ) (hq : 1 < q) : Function.Injective (classValue q) := by
  have hq0 : 0 < q := by linarith
  have hplus : 0 < q ^ 2 - q + 1 := by nlinarith [sq_nonneg (q - 1)]
  have hminus : 0 < q ^ 2 + q + 1 := by nlinarith [sq_nonneg q]
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [classValue] at hij ⊢ <;> nlinarith

def classFactor (q : ℚ) (i j : Fin 4) : Hecke q :=
  if j = i then 1 else
    (classValue q i - classValue q j)⁻¹ •
      (centralElement q - algebraMap ℚ (Hecke q) (classValue q j))

def classProjector (q : ℚ) (i : Fin 4) : Hecke q :=
  classFactor q i 0 * classFactor q i 1 * classFactor q i 2 * classFactor q i 3

theorem map_classFactor {H : Type*} [Ring H] [Algebra ℚ H]
    (q : ℚ) (i j k : Fin 4) (F : Hecke q →ₐ[ℚ] H)
    (hF : F (centralElement q) = algebraMap ℚ H (classValue q k)) :
    F (classFactor q i j) = if j = i then 1 else
      algebraMap ℚ H ((classValue q i - classValue q j)⁻¹ *
        (classValue q k - classValue q j)) := by
  by_cases h : j = i
  · simp only [classFactor, if_pos h, map_one]
  · simp only [classFactor, if_neg h, map_smul, map_sub, AlgHom.commutes, hF,
      Algebra.smul_def, map_mul, map_sub]

theorem map_classFactor_same {H : Type*} [Ring H] [Algebra ℚ H]
    (q : ℚ) (hq : 1 < q) (i j : Fin 4) (F : Hecke q →ₐ[ℚ] H)
    (hF : F (centralElement q) = algebraMap ℚ H (classValue q i)) :
    F (classFactor q i j) = 1 := by
  rw [map_classFactor q i j i F hF]
  by_cases h : j = i
  · rw [if_pos h]
  · rw [if_neg h, inv_mul_cancel₀, map_one]
    exact sub_ne_zero.mpr (fun he => h ((classValue_injective q hq he).symm))

theorem map_classFactor_zero {H : Type*} [Ring H] [Algebra ℚ H]
    (q : ℚ) (i k : Fin 4) (hik : i ≠ k) (F : Hecke q →ₐ[ℚ] H)
    (hF : F (centralElement q) = algebraMap ℚ H (classValue q k)) :
    F (classFactor q i k) = 0 := by
  rw [map_classFactor q i k k F hF, if_neg (Ne.symm hik), sub_self, mul_zero, map_zero]

theorem classProjector_values {H : Type*} [Ring H] [Algebra ℚ H]
    (q : ℚ) (hq : 1 < q) (i k : Fin 4) (F : Hecke q →ₐ[ℚ] H)
    (hF : F (centralElement q) = algebraMap ℚ H (classValue q k)) :
    F (classProjector q i) = if i = k then 1 else 0 := by
  by_cases h : i = k
  · subst k
    have hi (j : Fin 4) : F (classFactor q i j) = 1 :=
      map_classFactor_same q hq i j F hF
    rw [if_pos rfl]
    simp only [classProjector, map_mul, hi, mul_one]
  · rw [if_neg h]
    have hz := map_classFactor_zero q i k h F hF
    fin_cases k
    · change F (classFactor q i 0) = 0 at hz
      simp only [classProjector, map_mul, hz, zero_mul, mul_zero]
    · change F (classFactor q i 1) = 0 at hz
      simp only [classProjector, map_mul, hz, zero_mul, mul_zero]
    · change F (classFactor q i 2) = 0 at hz
      simp only [classProjector, map_mul, hz, zero_mul, mul_zero]
    · change F (classFactor q i 3) = 0 at hz
      simp only [classProjector, map_mul, hz, zero_mul, mul_zero]

end Feit.G2PrincipalCentralSeparationR27
