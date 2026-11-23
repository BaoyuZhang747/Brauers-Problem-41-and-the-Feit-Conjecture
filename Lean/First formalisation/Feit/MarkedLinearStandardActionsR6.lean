import Feit.MarkedLinearCoefficientAutomorphismsR6
import Feit.MarkedLinearGraphAutomorphismR6
import Feit.GeneralLinearDeterminantQuotientR3

/-! The concrete standard-action subgroup has an exact field/graph normal
form. Its graph uses the actual reversal of the two outside blocks. -/

noncomputable section
namespace Feit.MarkedLinearStandardActionsR6
open MarkedLinearParabolicGeometryR6 MatrixGraphFrobeniusR3
open MarkedLinearGraphAutomorphismR6

variable (K : Type*) [Field K] (l v : ℕ)

theorem coefficients_refl :
    (coefficients (RingEquiv.refl K) : MulAut (ambient K l v))=1 := by
  apply MulEquiv.ext
  intro g
  apply Units.ext
  rfl

theorem coefficients_comp (τ σ : K ≃+* K) :
    (coefficients τ : MulAut (ambient K l v))*coefficients σ=coefficients (σ.trans τ) := by
  apply MulEquiv.ext
  intro g
  apply Units.ext
  rfl

theorem coefficients_inv (τ : K ≃+* K) :
    (coefficients τ : MulAut (ambient K l v))⁻¹=coefficients τ.symm := by
  apply MulEquiv.ext
  intro g
  apply Units.ext
  rfl

theorem graph_coefficients (τ : K ≃+* K) :
    graph K l v*coefficients τ=coefficients τ*graph K l v := by
  apply MulEquiv.ext
  intro g
  apply Units.ext
  rfl

theorem graph_square : graph K l v*graph K l v=1 := by
  apply MulEquiv.ext
  exact graph_involutive K l v

theorem graph_inv : (graph K l v)⁻¹=graph K l v := by
  apply inv_eq_of_mul_eq_one_left
  exact graph_square K l v

def standardActions : Subgroup (MulAut (ambient K l v)) where
  carrier := fun s => ∃ τ : K ≃+* K, s=coefficients τ ∨ s=coefficients τ*graph K l v
  one_mem' := ⟨RingEquiv.refl K,Or.inl (coefficients_refl K l v).symm⟩
  mul_mem' := by
    rintro s t ⟨τ,rfl|rfl⟩ ⟨σ,rfl|rfl⟩
    · exact ⟨σ.trans τ,Or.inl (coefficients_comp K l v τ σ)⟩
    · refine ⟨σ.trans τ,Or.inr ?_⟩
      rw [← mul_assoc,coefficients_comp]
    · refine ⟨σ.trans τ,Or.inr ?_⟩
      rw [mul_assoc,graph_coefficients,← mul_assoc,coefficients_comp]
    · refine ⟨σ.trans τ,Or.inl ?_⟩
      calc
        (coefficients τ*graph K l v)*(coefficients σ*graph K l v) =
            coefficients τ*(graph K l v*coefficients σ)*graph K l v := by simp only [mul_assoc]
        _ = (coefficients τ*coefficients σ)*(graph K l v*graph K l v) := by
          rw [graph_coefficients]; simp only [mul_assoc]
        _ = coefficients (σ.trans τ) := by rw [coefficients_comp,graph_square,mul_one]
  inv_mem' := by
    rintro s ⟨τ,rfl|rfl⟩
    · exact ⟨τ.symm,Or.inl (coefficients_inv K l v τ)⟩
    · refine ⟨τ.symm,Or.inr ?_⟩
      rw [mul_inv_rev,graph_inv,coefficients_inv,graph_coefficients]

theorem normal_form (s : standardActions K l v) :
    ∃ τ : K ≃+* K, s.val=coefficients τ ∨ s.val=coefficients τ*graph K l v := s.property

theorem coefficients_mem (τ : K ≃+* K) :
    (coefficients τ : MulAut (ambient K l v)) ∈ standardActions K l v := ⟨τ,Or.inl rfl⟩

theorem graph_mem : graph K l v ∈ standardActions K l v := by
  refine ⟨RingEquiv.refl K,Or.inr ?_⟩
  rw [coefficients_refl,one_mul]

theorem parabolic_mem_iff (s : standardActions K l v) (g : ambient K l v) :
    s.val g ∈ parabolic K l v ↔ g ∈ parabolic K l v := by
  obtain ⟨τ,hs|hs⟩ := s.property
  · rw [hs]; exact MarkedLinearCoefficientAutomorphismsR6.parabolic_mem_iff K l v τ g
  · rw [hs]
    change coefficients τ (graph K l v g) ∈ parabolic K l v ↔ _
    rw [MarkedLinearCoefficientAutomorphismsR6.parabolic_mem_iff,
      MarkedLinearGraphAutomorphismR6.parabolic_mem_iff]

theorem levi_mem_iff (s : standardActions K l v) (g : ambient K l v) :
    s.val g ∈ levi K l v ↔ g ∈ levi K l v := by
  obtain ⟨τ,hs|hs⟩ := s.property
  · rw [hs]; exact MarkedLinearCoefficientAutomorphismsR6.levi_mem_iff K l v τ g
  · rw [hs]
    change coefficients τ (graph K l v g) ∈ levi K l v ↔ _
    rw [MarkedLinearCoefficientAutomorphismsR6.levi_mem_iff,
      MarkedLinearGraphAutomorphismR6.levi_mem_iff]

theorem determinant_one_iff (s : standardActions K l v) (g : ambient K l v) :
    (s.val g).val.det=1 ↔ g.val.det=1 := by
  obtain ⟨τ,hs|hs⟩ := s.property
  · rw [hs]; exact MarkedLinearCoefficientAutomorphismsR6.determinant_one_iff K l v τ g
  · rw [hs]
    change (coefficients τ (graph K l v g)).val.det=1 ↔ _
    rw [MarkedLinearCoefficientAutomorphismsR6.determinant_one_iff,
      MarkedLinearGraphAutomorphismR6.determinant_one_iff]

theorem specialImage_mem_iff (s : standardActions K l v) (g : ambient K l v) :
    s.val g ∈ GeneralLinearDeterminantQuotientR3.specialImage K (Index l v) ↔
      g ∈ GeneralLinearDeterminantQuotientR3.specialImage K (Index l v) := by
  rw [← GeneralLinearDeterminantQuotientR3.determinant_ker]
  change Matrix.GeneralLinearGroup.det (s.val g)=1 ↔ Matrix.GeneralLinearGroup.det g=1
  rw [Units.ext_iff,Units.ext_iff]
  exact determinant_one_iff K l v s g

end Feit.MarkedLinearStandardActionsR6
