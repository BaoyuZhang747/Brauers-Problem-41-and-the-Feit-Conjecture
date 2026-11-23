import Feit.TwistedMatrixBlocks
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Primitive central blocks, with a proved one-dimensional central image

For an actual split matrix decomposition, central multiplication in a selected
block is scalar. This proves primitivity and the dimension of the central image.
-/

noncomputable section
namespace Feit.TwistedGroupAlgebra

variable {K A ι : Type*} [Field K] [Ring A] [Algebra K A]
variable [DecidableEq ι] (d : ι → ℕ)
variable (E : A ≃ₐ[K] Π i, Matrix (Fin (d i)) (Fin (d i)) K)

theorem central_matrixBlock_scalar (z : Subalgebra.center K A) (i : ι) :
    ∃ r : K, E (z : A) i = r • (1 : Matrix (Fin (d i)) (Fin (d i)) K) := by
  have hcentral : E (z : A) i ∈ Set.center (Matrix (Fin (d i)) (Fin (d i)) K) := by
    rw [Semigroup.mem_center_iff]
    intro M
    have h := (Subalgebra.mem_center_iff.mp z.property) (E.symm (Pi.single i M))
    have hh := congrArg (fun a : A => E a i) h
    simpa using hh
  rw [Matrix.center_eq_range] at hcentral
  obtain ⟨r, hr⟩ := hcentral
  refine ⟨r, hr.symm.trans ?_⟩
  ext j k
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

theorem matrixBlock_mul_central_scalar (z : Subalgebra.center K A) (i : ι) :
    ∃ r : K, matrixBlockIdempotent d E i * (z : A) = r • matrixBlockIdempotent d E i := by
  obtain ⟨r, hr⟩ := central_matrixBlock_scalar d E z i
  refine ⟨r, E.injective ?_⟩
  funext j
  by_cases h : j = i
  · subst j; simpa using hr
  · simp [h]

def centralBlockIdempotent (i : ι) : Subalgebra.center K A :=
  ⟨matrixBlockIdempotent d E i, matrixBlockIdempotent_central d E i⟩

theorem centralBlockIdempotent_ne_zero (i : ι) [NeZero (d i)] :
    centralBlockIdempotent d E i ≠ 0 := by
  intro h
  exact matrixBlockIdempotent_ne_zero d E i (congrArg Subtype.val h)

theorem centralBlockIdempotent_idempotent (i : ι) :
    centralBlockIdempotent d E i * centralBlockIdempotent d E i =
      centralBlockIdempotent d E i :=
  Subtype.ext (matrixBlockIdempotent_idempotent d E i)

theorem centralBlock_mul_scalar (z : Subalgebra.center K A) (i : ι) :
    ∃ r : K, centralBlockIdempotent d E i * z = r • centralBlockIdempotent d E i := by
  obtain ⟨r, hr⟩ := matrixBlock_mul_central_scalar d E z i
  exact ⟨r, Subtype.ext hr⟩

theorem centralBlock_range_eq_span (i : ι) :
    (LinearMap.mulLeft K (centralBlockIdempotent d E i)).range =
      Submodule.span K {centralBlockIdempotent d E i} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨r, hr⟩ := centralBlock_mul_scalar d E w i
    exact Submodule.mem_span_singleton.mpr ⟨r, hr.symm⟩
  · intro hz
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨r • (1 : Subalgebra.center K A), ?_⟩
    change centralBlockIdempotent d E i * (r • 1) = _
    rw [Algebra.mul_smul_comm, mul_one]

theorem finrank_centralBlock (i : ι) [NeZero (d i)] :
    Module.finrank K (LinearMap.mulLeft K (centralBlockIdempotent d E i)).range = 1 := by
  rw [centralBlock_range_eq_span]
  exact finrank_span_singleton (centralBlockIdempotent_ne_zero d E i)

/-- The selected central idempotent has no nonzero proper central sub-idempotent. -/
theorem centralBlock_primitive (i : ι) [NeZero (d i)]
    (z : Subalgebra.center K A) (hz : z * z = z)
    (hbelow : centralBlockIdempotent d E i * z = z) :
    z = 0 ∨ z = centralBlockIdempotent d E i := by
  obtain ⟨r, hr⟩ := centralBlock_mul_scalar d E z i
  have hzr : z = r • centralBlockIdempotent d E i := hbelow.symm.trans hr
  have hrr : r * r = r := by
    apply smul_left_injective K (centralBlockIdempotent_ne_zero d E i)
    simpa only [hzr, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      centralBlockIdempotent_idempotent] using hz
  by_cases h : r = 0
  · left; simpa [h] using hzr
  · right
    have hrone : r = 1 := (mul_eq_left₀ h).mp hrr
    simpa [hrone] using hzr

end Feit.TwistedGroupAlgebra
