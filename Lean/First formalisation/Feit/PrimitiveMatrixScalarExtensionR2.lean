import Feit.PrimitiveMatrixRankOneR2

/-! The proved rank-one relation of a genuine primitive matrix idempotent
survives coefficient extension. It gives scalar corners over every extended
field directly, without assuming preservation of primitivity. -/

noncomputable section
namespace Feit.PrimitiveMatrixScalarExtensionR2
open StandardMatrixProductCornerR2 MatrixProductConstituentRangesR2
open PrimitiveIdempotentR2 PrimitiveMatrixRankOneR2

variable {K L : Type*} [Field K] [Field L]
  {ι : Type*} [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

/-- The explicit rank-one relation gives a scalar for every compression. -/
theorem rank_one_compress (e : MatrixProduct (K := K) n) (i : ι) (a b : n i)
    (hc : e i a b ≠ 0)
    (he : e = (e i a b)⁻¹ • (e * matrixUnit n i b a * e))
    (x : MatrixProduct (K := K) n) :
    e * x * e = ((e i a b)⁻¹ * (e * x * e : MatrixProduct (K := K) n) i a b) • e := by
  let u := matrixUnit (K := K) n i b a
  let c := e i a b
  have hu : e * u * e = c • e := by
    have h := congrArg (fun z => c • z) he
    simpa only [smul_smul, c, mul_inv_cancel₀ hc, one_smul] using h.symm
  calc
    e * x * e = (c⁻¹ • (e * u * e)) * x * (c⁻¹ • (e * u * e)) :=
      congrArg₂ (fun v w => v * x * w) he he
    _ = (c⁻¹ * c⁻¹) • ((e * u * e) * x * (e * u * e)) := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = (c⁻¹ * c⁻¹) • (e * (u * (e * x * e) * u) * e) := by
      congr 1
      noncomm_ring
    _ = (c⁻¹ * c⁻¹) • (e * ((e * x * e : MatrixProduct (K := K) n) i a b • u) * e) := by
      rw [matrixUnit_sandwich]
    _ = (c⁻¹ * c⁻¹) • ((e * x * e : MatrixProduct (K := K) n) i a b • (e * u * e)) := by
      simp only [mul_smul_comm, smul_mul_assoc]
    _ = _ := by
      rw [hu, smul_smul, smul_smul]
      congr 1
      dsimp [c]
      field_simp

/-- Actual entrywise extension on the finite product of matrix algebras. -/
def coefficientMap (f : K →+* L) : MatrixProduct (K := K) n →+* MatrixProduct (K := L) n where
  toFun x i := (x i).map f
  map_one' := by funext i; exact Matrix.map_one f (map_zero f) (map_one f)
  map_mul' x y := by funext i; exact Matrix.map_mul
  map_zero' := by funext i; simp
  map_add' x y := by funext i; ext a b; exact map_add f _ _

omit [DecidableEq ι] in
@[simp] theorem coefficientMap_apply (f : K →+* L) (x : MatrixProduct (K := K) n)
    (i : ι) (a b : n i) : coefficientMap n f x i a b = f (x i a b) := rfl

omit [DecidableEq ι] in
theorem coefficientMap_injective (f : K →+* L) : Function.Injective (coefficientMap n f) := by
  intro x y h
  funext i a b
  exact f.injective (congrArg (fun z : MatrixProduct (K := L) n => z i a b) h)

omit [DecidableEq ι] in
theorem coefficientMap_smul (f : K →+* L) (a : K) (x : MatrixProduct (K := K) n) :
    coefficientMap n f (a • x) = f a • coefficientMap n f x := by
  funext i b c
  exact map_mul f _ _

theorem coefficientMap_matrixUnit (f : K →+* L) (i : ι) (a b : n i) :
    coefficientMap n f (matrixUnit n i a b) = matrixUnit n i a b := by
  funext j
  by_cases h : j = i
  · subst j
    simp [coefficientMap, matrixUnit]
  · simp [coefficientMap, matrixUnit, h]

/-- The actual rank-one relation transports through the field embedding. -/
theorem exists_image_rank_one (f : K →+* L) (e : MatrixProduct (K := K) n)
    (he : IsPrimitive e) :
    ∃ i, ∃ a b : n i, coefficientMap n f e i a b ≠ 0 ∧
      coefficientMap n f e = (coefficientMap n f e i a b)⁻¹ •
        (coefficientMap n f e * matrixUnit n i b a * coefficientMap n f e) := by
  obtain ⟨i, a, b, hc, hform⟩ := exists_rank_one n e he
  refine ⟨i, a, b, ?_, ?_⟩
  · exact fun hz => hc (f.injective (hz.trans f.map_zero.symm))
  · have h := congrArg (coefficientMap n f) hform
    simpa only [coefficientMap_smul, map_mul, coefficientMap_matrixUnit,
      map_inv₀, coefficientMap_apply] using h

/-- Every compression of the scalar-extended primitive idempotent is scalar. -/
theorem image_compress_scalar (f : K →+* L) (e : MatrixProduct (K := K) n)
    (he : IsPrimitive e) (x : MatrixProduct (K := L) n) :
    ∃ a : L, coefficientMap n f e * x * coefficientMap n f e = a • coefficientMap n f e := by
  obtain ⟨i, a, b, hc, hform⟩ := exists_image_rank_one n f e he
  exact ⟨_, rank_one_compress n _ i a b hc hform x⟩

/-- The literal extended corner is scalar; this is a consequence, not a
primitivity-preservation or scalar-corner assumption. -/
theorem image_corner_scalar (f : K →+* L) (e : MatrixProduct (K := K) n)
    (he : IsPrimitive e) (x : (he.idempotent.map (coefficientMap n f)).Corner) :
    ∃ a : L, x.val = a • coefficientMap n f e := by
  obtain ⟨y, hy⟩ := x.property
  obtain ⟨a, ha⟩ := image_compress_scalar n f e he y
  exact ⟨a, hy.symm.trans ha⟩

end Feit.PrimitiveMatrixScalarExtensionR2
