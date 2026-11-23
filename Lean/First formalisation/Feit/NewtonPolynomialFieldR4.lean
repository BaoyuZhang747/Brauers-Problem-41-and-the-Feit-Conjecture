import Feit.FiniteNewtonDeterminantR3
import Feit.CharacterField

/-! Coefficient fields are preserved by the actual rational Newton recursion
and Jacobi--Trudi determinant. The polynomial subalgebra is the genuine image
of coefficient extension from an intermediate field; no polynomial lift or
character comparison is an input. -/

noncomputable section
open scoped BigOperators
namespace Feit.NewtonPolynomialFieldR4
open MvPolynomial FiniteNewtonDeterminantR3

variable {σ : Type*} (K : IntermediateField ℚ ℂ)

def coefficientAlgebra : Subalgebra ℚ (MvPolynomial σ ℂ) :=
  (MvPolynomial.mapAlgHom K.val).range

theorem mem_coefficientAlgebra_iff (p : MvPolynomial σ ℂ) :
    p ∈ coefficientAlgebra K ↔ ∀ d, p.coeff d ∈ K := by
  classical
  constructor
  · rintro ⟨q, rfl⟩ d
    change (MvPolynomial.map K.val.toRingHom q).coeff d ∈ K
    rw [coeff_map]
    exact (q.coeff d).property
  · intro hp
    change p ∈ Set.range (MvPolynomial.map K.val.toRingHom)
    apply mem_range_map_iff_coeffs_subset.mpr
    intro z hz
    obtain ⟨d, _, rfl⟩ := mem_coeffs_iff.mp hz
    exact ⟨⟨p.coeff d, hp d⟩, rfl⟩

theorem diagramExpression_mem (P : ℕ → MvPolynomial σ ℂ)
    (hP : ∀ j, P j ∈ coefficientAlgebra K) (μ : YoungDiagram) :
    diagramExpression P μ ∈ coefficientAlgebra K := by
  let S := coefficientAlgebra (σ := σ) K
  let P' : ℕ → S := fun j => ⟨P j, hP j⟩
  have he := map_diagramExpression S.val P' μ
  change (↑(diagramExpression P' μ) : MvPolynomial σ ℂ) = diagramExpression P μ at he
  rw [← he]
  exact (diagramExpression P' μ).property

theorem diagramExpression_coeff_mem (P : ℕ → MvPolynomial σ ℂ)
    (hP : ∀ j d, (P j).coeff d ∈ K) (μ : YoungDiagram) (d : σ →₀ ℕ) :
    (diagramExpression P μ).coeff d ∈ K :=
  (mem_coefficientAlgebra_iff K _).mp
    (diagramExpression_mem K P (fun j => (mem_coefficientAlgebra_iff K _).mpr (hP j)) μ) d

theorem prod_coeff_mem {I : Type*} [Fintype I] (p : I → MvPolynomial σ ℂ)
    (hp : ∀ i d, (p i).coeff d ∈ K) (d : σ →₀ ℕ) :
    (∏ i, p i).coeff d ∈ K := by
  classical
  apply (mem_coefficientAlgebra_iff K _).mp
  exact (coefficientAlgebra K).prod_mem fun i _ =>
    (mem_coefficientAlgebra_iff K _).mpr (hp i)

theorem smul_coeff_mem (z : ℂ) (hz : z ∈ K) (p : MvPolynomial σ ℂ)
    (hp : ∀ d, p.coeff d ∈ K) (d : σ →₀ ℕ) :
    (z • p).coeff d ∈ K := by
  rw [coeff_smul, smul_eq_mul]
  exact K.mul_mem hz (hp d)

end Feit.NewtonPolynomialFieldR4
