import Feit.CenteredStandardSemilinearLiftR3

/-! Literal coefficient automorphisms and inner conjugations of standard
finite GU. The inverse-transpose map is exactly the quadratic coefficient
automorphism on this group. The generated subgroup is defined without
assuming an automorphism-generation theorem. -/

noncomputable section
namespace Feit.StandardGeneralUnitaryAutomorphismsR3
open CenteredStandardUnitaryGroupR3 CenteredUnitaryCorrectedGroupsR3
open QuadraticFiniteFieldTraceOneR2 MatrixGraphFrobeniusR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2) (n : ℕ)

theorem mem_standardGU_group (u : (Matrix (Fin n) (Fin n) K)ˣ) :
    u ∈ standardGU F K hquad n ↔
      transposeUnit (sigma F K hquad).toRingEquiv u * u = 1 := by
  rw [mem_standardGU]
  exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩

theorem coefficients_transpose (τ : K ≃+* K) (u : (Matrix (Fin n) (Fin n) K)ˣ) :
    coefficients τ (transposeUnit (sigma F K hquad).toRingEquiv u) =
      transposeUnit (sigma F K hquad).toRingEquiv (coefficients τ u) := by
  apply Units.ext
  ext i j
  exact (CenteredUnitaryCoefficientGroupsR3.sigma_commute F K hquad τ (u.val j i)).symm

theorem coefficients_mem_iff (τ : K ≃+* K) (u : (Matrix (Fin n) (Fin n) K)ˣ) :
    coefficients τ u ∈ standardGU F K hquad n ↔ u ∈ standardGU F K hquad n := by
  rw [mem_standardGU_group, mem_standardGU_group, ← coefficients_transpose, ← map_mul]
  constructor
  · intro h
    exact (coefficients (I := Fin n) τ).injective (h.trans (map_one (coefficients τ)).symm)
  · intro h
    rw [h, map_one]

def coefficientAutomorphism (τ : K ≃+* K) : MulAut (standardGU F K hquad n) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ (coefficients τ)
    (coefficients_mem_iff F K hquad n τ)

@[simp] theorem coefficientAutomorphism_val (τ : K ≃+* K) (u : standardGU F K hquad n) :
    (coefficientAutomorphism F K hquad n τ u).val = coefficients τ u.val := rfl

theorem graph_eq_coefficients (u : standardGU F K hquad n) :
    inverseTranspose u.val = coefficients (sigma F K hquad).toRingEquiv u.val := by
  have h := (mem_standardGU_group F K hquad n u.val).mp u.property
  change (inverseTranspose (coefficients (sigma F K hquad).toRingEquiv u.val))⁻¹ * u.val = 1 at h
  have he : u.val = inverseTranspose (coefficients (sigma F K hquad).toRingEquiv u.val) :=
    (inv_mul_eq_one.mp h).symm
  have hh := congrArg inverseTranspose he
  simpa only [inverseTranspose, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    inverseTransposeUnit, Matrix.transpose_transpose] using hh

def graph : MulAut (standardGU F K hquad n) :=
  coefficientAutomorphism F K hquad n (sigma F K hquad).toRingEquiv

theorem graph_val (u : standardGU F K hquad n) :
    (graph F K hquad n u).val = inverseTranspose u.val :=
  (graph_eq_coefficients F K hquad n u).symm

def generators : Set (MulAut (standardGU F K hquad n)) :=
  {α | (∃ g : standardGU F K hquad n, α = MulAut.conj g) ∨
    (∃ τ : K ≃+* K, α = coefficientAutomorphism F K hquad n τ)}

def generated : Subgroup (MulAut (standardGU F K hquad n)) :=
  Subgroup.closure (generators F K hquad n)

theorem conjugation_mem (g : standardGU F K hquad n) :
    MulAut.conj g ∈ generated F K hquad n :=
  Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)

theorem coefficients_mem (τ : K ≃+* K) :
    coefficientAutomorphism F K hquad n τ ∈ generated F K hquad n :=
  Subgroup.subset_closure (Or.inr ⟨τ, rfl⟩)

theorem graph_mem : graph F K hquad n ∈ generated F K hquad n :=
  coefficients_mem F K hquad n _

end Feit.StandardGeneralUnitaryAutomorphismsR3


