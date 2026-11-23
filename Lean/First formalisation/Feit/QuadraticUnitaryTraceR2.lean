import Feit.QuadraticFrobeniusDescentR2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Star.Basic

/-! The rational unitary matrix trace form over a genuine quadratic finite
extension. Its values are the original matrix traces, not their field traces.
Constructive semilinear descent proves nondegeneracy in every characteristic.
The full skew-Hermitian space is used here; source grading compatibility is a
separate construction. -/

noncomputable section
namespace Feit.QuadraticUnitaryTraceR2
open QuadraticFiniteFieldTraceOneR2 QuadraticFrobeniusDescentR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

/-- The actual Frobenius star on the quadratic field. -/
@[instance_reducible] def fieldStarRing : StarRing K where
  star := sigma F K hquad
  star_involutive := sigma_involutive F K hquad
  star_mul := by intro x y; rw [map_mul, mul_comm]
  star_add := map_add (sigma F K hquad)

section Matrices
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The genuine Frobenius adjoint, as an F-linear map. -/
def adjoint : Matrix n n K →ₗ[F] Matrix n n K where
  toFun x := (x.map (sigma F K hquad)).transpose
  map_add' := by intro x y; ext i j; exact map_add (sigma F K hquad) _ _
  map_smul' := by intro a x; ext i j; exact map_smul (sigma F K hquad).toLinearMap a _

@[simp] theorem adjoint_apply (x : Matrix n n K) (i j : n) :
    adjoint F K hquad x i j = sigma F K hquad (x j i) := rfl

theorem adjoint_involutive : Function.Involutive (adjoint F K hquad (n := n)) := by
  intro x
  ext i j
  exact sigma_involutive F K hquad (x i j)

theorem adjoint_smul (a : K) (x : Matrix n n K) :
    adjoint F K hquad (a • x) = sigma F K hquad a • adjoint F K hquad x := by
  ext i j
  exact map_mul (sigma F K hquad) a (x j i)

theorem adjoint_mul (x y : Matrix n n K) :
    adjoint F K hquad (x * y) = adjoint F K hquad y * adjoint F K hquad x := by
  change ((sigma F K hquad).toRingHom.mapMatrix (x * y)).transpose =
    ((sigma F K hquad).toRingHom.mapMatrix y).transpose *
      ((sigma F K hquad).toRingHom.mapMatrix x).transpose
  rw [map_mul, Matrix.transpose_mul]

theorem trace_adjoint (x : Matrix n n K) :
    Matrix.trace (adjoint F K hquad x) = sigma F K hquad (Matrix.trace x) := by
  exact (AddMonoidHom.map_trace (sigma F K hquad) x).symm

/-- The actual rational unitary Lie space, including in characteristic two. -/
def skew : Submodule F (Matrix n n K) := skewSpace F (adjoint F K hquad)

@[simp] theorem mem_skew (x : Matrix n n K) :
    x ∈ skew F K hquad ↔ adjoint F K hquad x = -x := Iff.rfl

/-- Skew-Hermitian vectors span all matrices after extending scalars. -/
theorem span_skew : Submodule.span K (skew F K hquad (n := n) : Set (Matrix n n K)) = ⊤ :=
  span_skewSpace F K hquad (adjoint F K hquad)
    (adjoint_involutive F K hquad) (adjoint_smul F K hquad)

theorem trace_mul_fixed (x y : Matrix n n K)
    (hx : x ∈ skew F K hquad) (hy : y ∈ skew F K hquad) :
    sigma F K hquad (Matrix.trace (x * y)) = Matrix.trace (x * y) := by
  rw [← trace_adjoint, adjoint_mul, (mem_skew F K hquad y).mp hy,
    (mem_skew F K hquad x).mp hx, neg_mul_neg, Matrix.trace_mul_comm]

theorem trace_mul_pow_card (x y : Matrix n n K)
    (hx : x ∈ skew F K hquad) (hy : y ∈ skew F K hquad) :
    Matrix.trace (x * y) ^ Nat.card F = Matrix.trace (x * y) := by
  simpa only [sigma_apply] using trace_mul_fixed F K hquad x y hx hy

theorem trace_mul_mem_range (x y : Matrix n n K)
    (hx : x ∈ skew F K hquad) (hy : y ∈ skew F K hquad) :
    Matrix.trace (x * y) ∈ Set.range (algebraMap F K) :=
  fixed_mem_range F K hquad _ (trace_mul_fixed F K hquad x y hx hy)

/-- The base scalar whose image is exactly the original matrix trace. -/
def traceValue (x y : skew F K hquad (n := n)) : F :=
  (trace_mul_mem_range F K hquad x.val y.val x.property y.property).choose

@[simp] theorem algebraMap_traceValue (x y : skew F K hquad (n := n)) :
    algebraMap F K (traceValue F K hquad x y) = Matrix.trace (x.val * y.val) :=
  (trace_mul_mem_range F K hquad x.val y.val x.property y.property).choose_spec

/-- The descended F-bilinear form, with no additional field trace. -/
def tracePairing : skew F K hquad (n := n) →ₗ[F] skew F K hquad (n := n) →ₗ[F] F where
  toFun x :=
    { toFun := traceValue F K hquad x
      map_add' := by
        intro y z
        apply (algebraMap F K).injective
        simp only [map_add, algebraMap_traceValue, Submodule.coe_add, mul_add, Matrix.trace_add]
      map_smul' := by
        intro a y
        apply (algebraMap F K).injective
        simp only [RingHom.id_apply, smul_eq_mul, map_mul, algebraMap_traceValue,
          Submodule.coe_smul]
        rw [Matrix.mul_smul, Matrix.trace_smul, Algebra.smul_def] }
  map_add' := by
    intro x y
    ext z
    change traceValue F K hquad (x + y) z = traceValue F K hquad x z + traceValue F K hquad y z
    apply (algebraMap F K).injective
    simp only [map_add, algebraMap_traceValue,
      Submodule.coe_add, add_mul, Matrix.trace_add]
  map_smul' := by
    intro a x
    ext y
    change traceValue F K hquad (a • x) y = a • traceValue F K hquad x y
    apply (algebraMap F K).injective
    simp only [smul_eq_mul, map_mul, algebraMap_traceValue, Submodule.coe_smul]
    rw [Matrix.smul_mul, Matrix.trace_smul, Algebra.smul_def]

@[simp] theorem tracePairing_apply (x y : skew F K hquad (n := n)) :
    tracePairing F K hquad x y = traceValue F K hquad x y := rfl

@[simp] theorem algebraMap_tracePairing (x y : skew F K hquad (n := n)) :
    algebraMap F K (tracePairing F K hquad x y) = Matrix.trace (x.val * y.val) :=
  algebraMap_traceValue F K hquad x y

theorem tracePairing_symm (x y : skew F K hquad (n := n)) :
    tracePairing F K hquad x y = tracePairing F K hquad y x := by
  apply (algebraMap F K).injective
  rw [algebraMap_tracePairing, algebraMap_tracePairing, Matrix.trace_mul_comm]

/-- Constructive scalar descent and the actual matrix trace detect every
nonzero rational skew-Hermitian matrix, including in characteristic two. -/
theorem eq_zero_of_tracePairing (x : skew F K hquad (n := n))
    (hx : ∀ y, tracePairing F K hquad x y = 0) : x = 0 := by
  let l : Matrix n n K →ₗ[K] K :=
    { toFun := fun y => Matrix.trace (x.val * y)
      map_add' := by intro y z; simp [mul_add]
      map_smul' := by intro a y; simp }
  have hker : Submodule.span K (skew F K hquad (n := n) : Set (Matrix n n K)) ≤
      LinearMap.ker l := by
    apply Submodule.span_le.mpr
    intro y hy
    change Matrix.trace (x.val * y) = 0
    have hh := congrArg (algebraMap F K) (hx ⟨y, hy⟩)
    simpa only [algebraMap_tracePairing, map_zero] using hh
  rw [span_skew F K hquad] at hker
  apply Subtype.ext
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro y
  have hh : l y = 0 := hker (Submodule.mem_top : y ∈ ⊤)
  simpa [l] using hh

theorem tracePairing_injective : Function.Injective (tracePairing F K hquad (n := n)) := by
  intro x y hxy
  have hz : x - y = 0 := eq_zero_of_tracePairing F K hquad (x - y) (by
    intro z
    simp only [map_sub, LinearMap.sub_apply, LinearMap.congr_fun hxy z, sub_self])
  exact sub_eq_zero.mp hz

theorem tracePairing_bijective : Function.Bijective (tracePairing F K hquad (n := n)) := by
  let : FiniteDimensional F K := finiteDimensional F K hquad
  exact ⟨tracePairing_injective F K hquad,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq])).mp
        (tracePairing_injective F K hquad)⟩

/-- The rational unitary trace form is a genuine perfect duality. -/
def traceDualEquiv : skew F K hquad (n := n) ≃ₗ[F] Module.Dual F (skew F K hquad (n := n)) :=
  LinearEquiv.ofBijective (tracePairing F K hquad) (tracePairing_bijective F K hquad)

@[simp] theorem algebraMap_traceDualEquiv (x y : skew F K hquad (n := n)) :
    algebraMap F K (traceDualEquiv F K hquad x y) = Matrix.trace (x.val * y.val) :=
  algebraMap_tracePairing F K hquad x y

end Matrices
end Feit.QuadraticUnitaryTraceR2
