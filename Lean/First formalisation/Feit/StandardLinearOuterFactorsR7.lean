import Feit.StandardLinearGenerationR3
import Feit.LiftedPairFactorizationR6
import Feit.GeneralLinearDeterminantQuotientR3

/-! Literal normal forms for every actual SL automorphism. The registered
projective generation input is used only after constructing actual lifts
and GL-conjugation/field/graph factors for the generated subgroup. No
factorization or scalar-label invariance is supplied as a premise. -/

noncomputable section
open scoped Classical
namespace Feit.StandardLinearOuterFactorsR7
open Matrix StandardLinearAutomorphismsR3

variable (F I : Type) [Field F] [Fintype I] [DecidableEq I]

def conjugationHom : GeneralLinearGroup I F →* MulAut (SpecialLinearGroup I F) where
  toFun := LinearMatrixConjugationR3.specialLinear
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply SpecialLinearGroup.toGL_injective
    rw [LinearMatrixConjugationR3.toGL_specialLinear]
    simp
  map_mul' g k := by
    apply MulEquiv.ext
    exact LinearMatrixConjugationR3.specialLinear_mul g k

theorem conjugation_square (g : GeneralLinearGroup I F) (x : SpecialLinearGroup I F) :
    SpecialLinearGroup.toGL (conjugationHom F I g x)=g*SpecialLinearGroup.toGL x*g⁻¹ :=
  LinearMatrixConjugationR3.toGL_specialLinear g x

theorem coefficients_square (tau : F ≃+* F) (x : SpecialLinearGroup I F) :
    MatrixGraphFrobeniusR3.coefficients tau (SpecialLinearGroup.toGL x)=
      SpecialLinearGroup.toGL (LinearCoefficientAutomorphismsR3.specialLinear tau x) := by
  apply Units.ext
  rfl

theorem coefficients_refl :
    (LinearCoefficientAutomorphismsR3.specialLinear (RingEquiv.refl F) : MulAut (SpecialLinearGroup I F))=1 := by
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  rfl

theorem coefficients_comp (tau sigma : F ≃+* F) :
    (LinearCoefficientAutomorphismsR3.specialLinear tau : MulAut (SpecialLinearGroup I F))*
      LinearCoefficientAutomorphismsR3.specialLinear sigma=
        LinearCoefficientAutomorphismsR3.specialLinear (sigma.trans tau) := by
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  rfl

theorem coefficients_inv (tau : F ≃+* F) :
    (LinearCoefficientAutomorphismsR3.specialLinear tau : MulAut (SpecialLinearGroup I F))⁻¹=
      LinearCoefficientAutomorphismsR3.specialLinear tau.symm := by
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  rfl

theorem graph_coefficients (tau : F ≃+* F) :
    graph F I*LinearCoefficientAutomorphismsR3.specialLinear tau=
      LinearCoefficientAutomorphismsR3.specialLinear tau*graph F I := by
  apply MulEquiv.ext
  intro x
  apply SpecialLinearGroup.toGL_injective
  change SpecialLinearGroup.toGL (graph F I (LinearCoefficientAutomorphismsR3.specialLinear tau x))=
    SpecialLinearGroup.toGL (LinearCoefficientAutomorphismsR3.specialLinear tau (graph F I x))
  rw [toGL_graph,←coefficients_square,←coefficients_square,toGL_graph]
  apply Units.ext
  rfl

theorem graph_square : graph F I*graph F I=1 := by
  apply MulEquiv.ext
  intro x
  apply SpecialLinearGroup.toGL_injective
  change SpecialLinearGroup.toGL (graph F I (graph F I x))=SpecialLinearGroup.toGL x
  rw [toGL_graph,toGL_graph]
  exact MatrixGraphFrobeniusR3.inverseTranspose.left_inv _

theorem graph_inv : (graph F I)⁻¹=graph F I := by
  apply inv_eq_of_mul_eq_one_left
  exact graph_square F I

def standardActions : Subgroup (MulAut (SpecialLinearGroup I F)) where
  carrier := fun b => ∃ tau : F ≃+* F,
    b=LinearCoefficientAutomorphismsR3.specialLinear tau ∨
      b=LinearCoefficientAutomorphismsR3.specialLinear tau*graph F I
  one_mem' := ⟨RingEquiv.refl F,Or.inl (coefficients_refl F I).symm⟩
  mul_mem' := by
    rintro a b ⟨tau,rfl|rfl⟩ ⟨sigma,rfl|rfl⟩
    · exact ⟨sigma.trans tau,Or.inl (coefficients_comp F I tau sigma)⟩
    · refine ⟨sigma.trans tau,Or.inr ?_⟩
      rw [←mul_assoc,coefficients_comp]
    · refine ⟨sigma.trans tau,Or.inr ?_⟩
      rw [mul_assoc,graph_coefficients,←mul_assoc,coefficients_comp]
    · refine ⟨sigma.trans tau,Or.inl ?_⟩
      calc
        (LinearCoefficientAutomorphismsR3.specialLinear tau*graph F I)*
            (LinearCoefficientAutomorphismsR3.specialLinear sigma*graph F I)=
            LinearCoefficientAutomorphismsR3.specialLinear tau*
              (graph F I*LinearCoefficientAutomorphismsR3.specialLinear sigma)*graph F I := by
                simp only [mul_assoc]
        _ = (LinearCoefficientAutomorphismsR3.specialLinear tau*
              LinearCoefficientAutomorphismsR3.specialLinear sigma)*(graph F I*graph F I) := by
                rw [graph_coefficients]; simp only [mul_assoc]
        _ = LinearCoefficientAutomorphismsR3.specialLinear (sigma.trans tau) := by
          rw [coefficients_comp,graph_square,mul_one]
  inv_mem' := by
    rintro b ⟨tau,rfl|rfl⟩
    · exact ⟨tau.symm,Or.inl (coefficients_inv F I tau)⟩
    · refine ⟨tau.symm,Or.inr ?_⟩
      rw [_root_.mul_inv_rev,graph_inv,coefficients_inv,graph_coefficients]

theorem coefficients_mem (tau : F ≃+* F) :
    LinearCoefficientAutomorphismsR3.specialLinear tau∈standardActions F I := ⟨tau,Or.inl rfl⟩

theorem graph_mem : graph F I∈standardActions F I := by
  refine ⟨RingEquiv.refl F,Or.inr ?_⟩
  rw [coefficients_refl,one_mul]

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem generator_factor (a : MulAut (SpecialLinearGroup I F))
    (ha : a∈generators F I p) :
    LiftedPairFactorizationR6.HasLiftPairFactor SpecialLinearGroup.toGL
      (conjugationHom F I) (standardActions F I) a := by
  rcases ha with ⟨g,rfl⟩ | ⟨tau,rfl⟩ | rfl
  · refine ⟨MulAut.conj g,?_,g,1,?_⟩
    · intro x
      exact (conjugation_square F I g x).symm
    · simp only [Subgroup.coe_one,mul_one]
      rfl
  · refine ⟨MatrixGraphFrobeniusR3.coefficients tau.toRingEquiv,?_,1,
      ⟨LinearCoefficientAutomorphismsR3.specialLinear tau.toRingEquiv,coefficients_mem F I _⟩,?_⟩
    · exact coefficients_square F I tau.toRingEquiv
    · simp only [map_one,one_mul]
  · refine ⟨MatrixGraphFrobeniusR3.inverseTranspose,?_,1,⟨graph F I,graph_mem F I⟩,?_⟩
    · intro x
      exact (toGL_graph F I x).symm
    · simp only [map_one,one_mul]

theorem generated_factor (a : MulAut (SpecialLinearGroup I F))
    (ha : a∈generated F I p) :
    LiftedPairFactorizationR6.HasLiftPairFactor SpecialLinearGroup.toGL
      (conjugationHom F I) (standardActions F I) a :=
  LiftedPairFactorizationR6.closure_hasLiftPairFactor SpecialLinearGroup.toGL
    SpecialLinearGroup.toGL_injective (conjugationHom F I) (conjugation_square F I)
    (standardActions F I) (generators F I p) (generator_factor F I p) a ha

variable [Finite F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup I F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F I)]

include p hKL in
theorem full_factor (hn : 3≤Fintype.card I) (a : MulAut (SpecialLinearGroup I F)) :
    LiftedPairFactorizationR6.HasLiftPairFactor SpecialLinearGroup.toGL
      (conjugationHom F I) (standardActions F I) a := by
  apply generated_factor F I p a
  rw [StandardLinearGenerationR3.generated_eq_top hKL p F I hn]
  trivial

include p hKL in
theorem full_normal_form (hn : 3≤Fintype.card I) (a : MulAut (SpecialLinearGroup I F)) :
    ∃ g : GeneralLinearGroup I F, ∃ tau : F ≃+* F,
      a=LinearMatrixConjugationR3.specialLinear g*LinearCoefficientAutomorphismsR3.specialLinear tau ∨
      a=LinearMatrixConjugationR3.specialLinear g*
        (graph F I*LinearCoefficientAutomorphismsR3.specialLinear tau) := by
  obtain ⟨E,hE,g,b,he⟩ := full_factor F I p hKL hn a
  obtain ⟨tau,hb|hb⟩ := b.property
  · exact ⟨g,tau,Or.inl (he.trans (congrArg (conjugationHom F I g*·) hb))⟩
  · refine ⟨g,tau,Or.inr ?_⟩
    rw [he,hb,←graph_coefficients]
    rfl

include p hKL in
theorem conjugation_range_normal (hn : 3≤Fintype.card I) : (conjugationHom F I).range.Normal where
  conj_mem := by
    rintro b ⟨g,rfl⟩ a
    obtain ⟨E,hE,k,s,hs⟩ := full_factor F I p hKL hn a
    refine ⟨E g,?_⟩
    have hc := LiftedPairFactorizationR6.covariance SpecialLinearGroup.toGL
      SpecialLinearGroup.toGL_injective (conjugationHom F I) (conjugation_square F I) a E hE g
    rw [hc,mul_assoc,mul_inv_cancel,mul_one]

end Feit.StandardLinearOuterFactorsR7
