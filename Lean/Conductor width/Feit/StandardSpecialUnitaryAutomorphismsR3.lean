import Feit.StandardGeneralUnitaryAutomorphismsR3
import Feit.CenteredStandardSpecialUnitaryR3

/-! Concrete standard SU automorphisms: conjugation by actual standard GU
matrices and every actual coefficient ring automorphism. Inverse transpose
is the already included quadratic coefficient automorphism. The closure is
defined without a claim that it equals the full automorphism group. -/

noncomputable section
namespace Feit.StandardSpecialUnitaryAutomorphismsR3
open CenteredStandardSpecialUnitaryR3 CenteredStandardUnitaryGroupR3
open MatrixGraphFrobeniusR3 QuadraticFiniteFieldTraceOneR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2) (n : ℕ)

theorem conjugation_mem_GU_iff (g : standardGU F K hquad n) (u : (Matrix (Fin n) (Fin n) K)ˣ) :
    g.val * u * g.val⁻¹ ∈ standardGU F K hquad n ↔ u ∈ standardGU F K hquad n := by
  constructor
  · intro hu
    have h := (standardGU F K hquad n).mul_mem
      ((standardGU F K hquad n).mul_mem ((standardGU F K hquad n).inv_mem g.property) hu) g.property
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using h
  · intro hu
    exact (standardGU F K hquad n).mul_mem
      ((standardGU F K hquad n).mul_mem g.property hu)
      ((standardGU F K hquad n).inv_mem g.property)

theorem conjugation_det (g u : (Matrix (Fin n) (Fin n) K)ˣ) :
    (g * u * g⁻¹).val.det = u.val.det := by
  change (g.val * u.val * (g⁻¹).val).det = _
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    Units.mul_inv, Matrix.det_one, one_mul]

theorem conjugation_mem_SU_iff (g : standardGU F K hquad n) (u : (Matrix (Fin n) (Fin n) K)ˣ) :
    g.val * u * g.val⁻¹ ∈ standardSU F K hquad n ↔ u ∈ standardSU F K hquad n := by
  rw [mem_standardSU, mem_standardSU, conjugation_mem_GU_iff, conjugation_det]

def conjugation (g : standardGU F K hquad n) : MulAut (standardSU F K hquad n) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ (MulAut.conj g.val)
    (conjugation_mem_SU_iff F K hquad n g)

@[simp] theorem conjugation_val (g : standardGU F K hquad n) (u : standardSU F K hquad n) :
    (conjugation F K hquad n g u).val = g.val * u.val * g.val⁻¹ := rfl

theorem coefficients_mem_SU_iff (τ : K ≃+* K) (u : (Matrix (Fin n) (Fin n) K)ˣ) :
    coefficients τ u ∈ standardSU F K hquad n ↔ u ∈ standardSU F K hquad n := by
  rw [mem_standardSU, mem_standardSU, StandardGeneralUnitaryAutomorphismsR3.coefficients_mem_iff]
  have hd : (coefficients τ u).val.det = τ u.val.det := (RingHom.map_det τ.toRingHom u.val).symm
  rw [hd]
  apply and_congr_right
  intro _
  rw [← τ.map_one, τ.injective.eq_iff, τ.map_one]

def coefficientAutomorphism (τ : K ≃+* K) : MulAut (standardSU F K hquad n) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ (coefficients τ)
    (coefficients_mem_SU_iff F K hquad n τ)

@[simp] theorem coefficientAutomorphism_val (τ : K ≃+* K) (u : standardSU F K hquad n) :
    (coefficientAutomorphism F K hquad n τ u).val = coefficients τ u.val := rfl

def graph : MulAut (standardSU F K hquad n) :=
  coefficientAutomorphism F K hquad n (sigma F K hquad).toRingEquiv

theorem graph_val (u : standardSU F K hquad n) :
    (graph F K hquad n u).val = inverseTranspose u.val :=
  (StandardGeneralUnitaryAutomorphismsR3.graph_eq_coefficients F K hquad n (toGU F K hquad n u)).symm

def semilinear (g : standardGU F K hquad n) (τ : K ≃+* K) : MulAut (standardSU F K hquad n) :=
  (coefficientAutomorphism F K hquad n τ).trans (conjugation F K hquad n g)

@[simp] theorem semilinear_val (g : standardGU F K hquad n) (τ : K ≃+* K)
    (u : standardSU F K hquad n) :
    (semilinear F K hquad n g τ u).val = g.val * coefficients τ u.val * g.val⁻¹ := rfl

def generators : Set (MulAut (standardSU F K hquad n)) :=
  {α | (∃ g : standardGU F K hquad n, α = conjugation F K hquad n g) ∨
    (∃ τ : K ≃+* K, α = coefficientAutomorphism F K hquad n τ)}

def generated : Subgroup (MulAut (standardSU F K hquad n)) :=
  Subgroup.closure (generators F K hquad n)

theorem conjugation_mem (g : standardGU F K hquad n) :
    conjugation F K hquad n g ∈ generated F K hquad n :=
  Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)

theorem coefficients_mem (τ : K ≃+* K) :
    coefficientAutomorphism F K hquad n τ ∈ generated F K hquad n :=
  Subgroup.subset_closure (Or.inr ⟨τ, rfl⟩)

theorem graph_mem : graph F K hquad n ∈ generated F K hquad n :=
  coefficients_mem F K hquad n _

theorem semilinear_mem (g : standardGU F K hquad n) (τ : K ≃+* K) :
    semilinear F K hquad n g τ ∈ generated F K hquad n :=
  (generated F K hquad n).mul_mem (conjugation_mem F K hquad n g) (coefficients_mem F K hquad n τ)

theorem conjugation_inner (g : standardSU F K hquad n) :
    conjugation F K hquad n (toGU F K hquad n g) = MulAut.conj g := by
  ext u
  rfl

theorem inner_le_generated : (MulAut.conj : standardSU F K hquad n →*
    MulAut (standardSU F K hquad n)).range ≤ generated F K hquad n := by
  rintro _ ⟨g, rfl⟩
  rw [← conjugation_inner]
  exact conjugation_mem F K hquad n _

end Feit.StandardSpecialUnitaryAutomorphismsR3

