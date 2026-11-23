import Feit.QuadraticTraceRatioR16
import Mathlib.RingTheory.Flat.Basic

/-! The scalar normalizing an actual scalar-extended trace-zero operator lies
in the original field. The same scalar is recovered by traces over that field,
and the quadratic is reflected through faithful scalar extension. -/
noncomputable section
open scoped TensorProduct
namespace Feit.QuadraticNormalizationDescentR16

variable {K L V : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]

theorem scalar_and_quadratic_descend (A : Module.End K V)
    (hzero : LinearMap.trace K V A = 0) (q : K) (hq : q ≠ 0) (hqone : q ≠ 1)
    (c : L) (hc : c ≠ 0)
    (hquad : (c • A.baseChange L) ^ 2 =
      (algebraMap K L q - 1) • (c • A.baseChange L) +
        algebraMap K L q • (1 : Module.End L (L ⊗[K] V))) :
    ∃ cK : K, cK ≠ 0 ∧ algebraMap K L cK = c ∧
      cK = (q - 1) * LinearMap.trace K V (A ^ 2) / LinearMap.trace K V (A ^ 3) ∧
      (cK • A) ^ 2 = (q - 1) • (cK • A) + q • (1 : Module.End K V) := by
  have htrace (m : ℕ) :
      LinearMap.trace L (L ⊗[K] V) (A.baseChange L ^ m) =
        algebraMap K L (LinearMap.trace K V (A ^ m)) := by
    rw [← LinearMap.baseChange_pow, LinearMap.trace_baseChange]
  have hzeroL : LinearMap.trace L (L ⊗[K] V) (A.baseChange L) = 0 := by
    rw [LinearMap.trace_baseChange, hzero, map_zero]
  have hdim : LinearMap.trace L (L ⊗[K] V) 1 ≠ 0 := by
    rw [← LinearMap.baseChange_one (A := L) K V, LinearMap.trace_baseChange,
      LinearMap.trace_one]
    exact (map_ne_zero (algebraMap K L)).mpr
      (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := V)).ne')
  have hqL : algebraMap K L q ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hq
  have hqoneL : algebraMap K L q ≠ 1 := by
    intro h
    apply hqone
    apply (algebraMap K L).injective
    simpa only [map_one] using h
  obtain ⟨_, _, hcvalue⟩ := QuadraticTraceRatioR16.scalar_eq_ratio
    (LinearMap.trace L (L ⊗[K] V)) hdim (A.baseChange L) hzeroL
      c (algebraMap K L q) hc hqL hqoneL hquad
  let cK : K := (q - 1) * LinearMap.trace K V (A ^ 2) / LinearMap.trace K V (A ^ 3)
  have hmap : algebraMap K L cK = c := by
    rw [hcvalue, htrace 2, htrace 3]
    dsimp only [cK]
    rw [map_div₀, map_mul, map_sub, map_one]
  have hcK : cK ≠ 0 := by
    intro h
    apply hc
    rw [← hmap, h, map_zero]
  refine ⟨cK, hcK, hmap, rfl, ?_⟩
  have hsmul (s : K) (X : Module.End K V) :
      (s • X).baseChange L = algebraMap K L s • X.baseChange L := by
    rw [LinearMap.baseChange_smul, algebraMap_smul]
  have hinj : Function.Injective (Module.End.baseChangeHom K L V) :=
    LinearMap.baseChangeHom_injective K V L
  apply hinj
  change ((cK • A) ^ 2).baseChange L =
    ((q - 1) • (cK • A) + q • (1 : Module.End K V)).baseChange L
  simpa only [LinearMap.baseChange_pow, LinearMap.baseChange_add, hsmul,
    LinearMap.baseChange_one, map_sub, map_one, hmap] using hquad

end Feit.QuadraticNormalizationDescentR16
