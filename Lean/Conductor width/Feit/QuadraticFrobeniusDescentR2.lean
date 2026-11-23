import Feit.QuadraticFiniteFieldTraceOneR2

/-! Constructive descent for the genuine Frobenius involution of a quadratic
finite field. Skew vectors span after extending scalars, in every characteristic.
No field trace is applied to a descended bilinear pairing. -/

noncomputable section
namespace Feit.QuadraticFrobeniusDescentR2
open QuadraticFiniteFieldTraceOneR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

/-- A fixed scalar is an actual scalar from the base field. The trace-one
coefficient gives a witness; this does not alter the scalar being descended. -/
theorem fixed_mem_range (x : K) (hx : sigma F K hquad x = x) :
    x ∈ Set.range (algebraMap F K) := by
  refine ⟨Algebra.trace F K (delta F K hquad * x), ?_⟩
  rw [trace_formula F K hquad]
  rw [← sigma_apply F K hquad]
  rw [map_mul, hx, ← add_mul, delta_add_sigma, one_mul]

theorem mem_range_iff_fixed (x : K) :
    x ∈ Set.range (algebraMap F K) ↔ sigma F K hquad x = x := by
  constructor
  · rintro ⟨a, rfl⟩
    exact (sigma F K hquad).commutes a
  · exact fixed_mem_range F K hquad x

/-- The quadratic Frobenius is genuinely nonidentity. -/
theorem exists_moved_scalar : ∃ t : K, sigma F K hquad t ≠ t := by
  let : Fintype F := Fintype.ofFinite F
  let : Finite K := finite_extension F K hquad
  let : FiniteDimensional F K := finiteDimensional F K hquad
  have ho : orderOf (sigma F K hquad) = 2 := by
    simpa only [sigma, hquad] using FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F K
  by_contra! h
  have he : sigma F K hquad = 1 := by
    ext x
    exact h x
  rw [he, orderOf_one] at ho
  omega

section Vectors
variable {V : Type*} [AddCommGroup V] [Module K V] [Module F V]
    [IsScalarTower F K V]
    (J : V →ₗ[F] V) (hJ : Function.Involutive J)
    (hsemi : ∀ (a : K) (v : V), J (a • v) = sigma F K hquad a • J v)

/-- The actual F-subspace of skew vectors for the specified semilinear involution. -/
def skewSpace : Submodule F V where
  carrier := {v | J v = -v}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change J (x + y) = -(x + y)
    rw [map_add, hx, hy, neg_add]
  smul_mem' := by
    intro a x hx
    change J (a • x) = -(a • x)
    rw [map_smul, hx, smul_neg]

@[simp] theorem mem_skewSpace (v : V) : v ∈ skewSpace F J ↔ J v = -v := Iff.rfl

include hJ in
theorem sub_involution_mem (v : V) : v - J v ∈ skewSpace F J := by
  change J (v - J v) = -(v - J v)
  rw [map_sub, hJ]
  abel

include hJ hsemi in
/-- The actual skew vectors span the whole space over the quadratic field.
This is constructive descent and uses no division by two. -/
theorem span_skewSpace : Submodule.span K (skewSpace F J : Set V) = ⊤ := by
  obtain ⟨t, ht⟩ := exists_moved_scalar F K hquad
  apply top_unique
  intro v _
  let S := Submodule.span K (skewSpace F J : Set V)
  have h₁ : v - J v ∈ S := Submodule.subset_span (sub_involution_mem F J hJ v)
  have h₂ : t • v - J (t • v) ∈ S :=
    Submodule.subset_span (sub_involution_mem F J hJ (t • v))
  have h₃ : (t - sigma F K hquad t) • v ∈ S := by
    have hh := S.sub_mem h₂ (S.smul_mem (sigma F K hquad t) h₁)
    rw [hsemi, smul_sub] at hh
    convert hh using 1
    rw [sub_smul]
    abel
  have ht' : t - sigma F K hquad t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have hh := S.smul_mem (t - sigma F K hquad t)⁻¹ h₃
  simpa only [smul_smul, inv_mul_cancel₀ ht', one_smul] using hh

end Vectors
end Feit.QuadraticFrobeniusDescentR2
