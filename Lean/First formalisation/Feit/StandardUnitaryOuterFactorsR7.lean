import Feit.StandardUnitaryFullPairSupplementR3
import Feit.LiftedPairFactorizationR6
import Feit.UnitaryDeterminantRestrictionR4

/-! Every actual standard SU automorphism is a literal GU conjugation
followed by a coefficient automorphism of the SAME quadratic field. The
ambient GU lift and its inclusion square are constructed for every generated
word, before using the registered projective classification. Inverse transpose
is already the actual quadratic coefficient map. No factorization premise or
arbitrary action on the source label is supplied. -/

noncomputable section
open scoped Classical
namespace Feit.StandardUnitaryOuterFactorsR7
open Matrix CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardSpecialUnitaryAutomorphismsR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ)

def conjugationHom : standardGU F K hquad n →* MulAut (standardSU F K hquad n) where
  toFun := conjugation F K hquad n
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change (1 : (Matrix (Fin n) (Fin n) K)ˣ)*x.val*1⁻¹=x.val
    simp
  map_mul' g k := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change (g.val*k.val)*x.val*(g.val*k.val)⁻¹=
      g.val*(k.val*x.val*k.val⁻¹)*g.val⁻¹
    simp only [_root_.mul_inv_rev,mul_assoc]

theorem conjugation_square (g : standardGU F K hquad n) (x : standardSU F K hquad n) :
    toGU F K hquad n (conjugationHom F K hquad n g x)=g*toGU F K hquad n x*g⁻¹ := by
  apply Subtype.ext
  rfl

theorem coefficients_square (tau : K ≃+* K) (x : standardSU F K hquad n) :
    StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau
      (toGU F K hquad n x)=
        toGU F K hquad n (coefficientAutomorphism F K hquad n tau x) := by
  apply Subtype.ext
  rfl

theorem coefficients_refl : coefficientAutomorphism F K hquad n (RingEquiv.refl K)=1 := by
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  rfl

theorem coefficients_comp (tau sigma : K ≃+* K) :
    coefficientAutomorphism F K hquad n tau*coefficientAutomorphism F K hquad n sigma=
      coefficientAutomorphism F K hquad n (sigma.trans tau) := by
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  rfl

theorem coefficients_inv (tau : K ≃+* K) :
    (coefficientAutomorphism F K hquad n tau)⁻¹=coefficientAutomorphism F K hquad n tau.symm := by
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  rfl

def standardActions : Subgroup (MulAut (standardSU F K hquad n)) where
  carrier := fun b => ∃tau : K ≃+* K,b=coefficientAutomorphism F K hquad n tau
  one_mem' := ⟨RingEquiv.refl K,(coefficients_refl F K hquad n).symm⟩
  mul_mem' := by
    rintro a b ⟨tau,rfl⟩ ⟨sigma,rfl⟩
    exact ⟨sigma.trans tau,coefficients_comp F K hquad n tau sigma⟩
  inv_mem' := by
    rintro b ⟨tau,rfl⟩
    exact ⟨tau.symm,coefficients_inv F K hquad n tau⟩

theorem coefficients_mem (tau : K ≃+* K) :
    coefficientAutomorphism F K hquad n tau∈standardActions F K hquad n := ⟨tau,rfl⟩

theorem generator_factor (a : MulAut (standardSU F K hquad n))
    (ha : a∈generators F K hquad n) :
    LiftedPairFactorizationR6.HasLiftPairFactor (toGU F K hquad n)
      (conjugationHom F K hquad n) (standardActions F K hquad n) a := by
  rcases ha with ⟨g,rfl⟩ | ⟨tau,rfl⟩
  · refine ⟨MulAut.conj g,?_,g,1,?_⟩
    · intro x
      exact (conjugation_square F K hquad n g x).symm
    · simp only [Subgroup.coe_one,mul_one]
      rfl
  · refine ⟨StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau,
      coefficients_square F K hquad n tau,1,
      ⟨coefficientAutomorphism F K hquad n tau,coefficients_mem F K hquad n tau⟩,?_⟩
    simp only [map_one,one_mul]

theorem generated_factor (a : MulAut (standardSU F K hquad n))
    (ha : a∈generated F K hquad n) :
    LiftedPairFactorizationR6.HasLiftPairFactor (toGU F K hquad n)
      (conjugationHom F K hquad n) (standardActions F K hquad n) a :=
  LiftedPairFactorizationR6.closure_hasLiftPairFactor (toGU F K hquad n)
    (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad n)
    (conjugationHom F K hquad n) (conjugation_square F K hquad n)
    (standardActions F K hquad n) (generators F K hquad n)
    (generator_factor F K hquad n) a ha

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]

include hKL in
theorem full_factor (hn : 3≤n) (a : MulAut (standardSU F K hquad n)) :
    LiftedPairFactorizationR6.HasLiftPairFactor (toGU F K hquad n)
      (conjugationHom F K hquad n) (standardActions F K hquad n) a := by
  apply generated_factor F K hquad n a
  rw [StandardUnitaryFullPairSupplementR3.generated_eq_top hKL F K hquad n hn]
  trivial

include hKL in
theorem full_normal_form (hn : 3≤n) (a : MulAut (standardSU F K hquad n)) :
    ∃g : standardGU F K hquad n,∃tau : K ≃+* K,
      a=conjugation F K hquad n g*coefficientAutomorphism F K hquad n tau := by
  obtain ⟨E,hE,g,b,he⟩ := full_factor F K hquad n hKL hn a
  obtain ⟨tau,hb⟩ := b.property
  exact ⟨g,tau,he.trans (congrArg (conjugationHom F K hquad n g*·) hb)⟩

include hKL in
theorem conjugation_range_normal (hn : 3≤n) : (conjugationHom F K hquad n).range.Normal where
  conj_mem := by
    rintro b ⟨g,rfl⟩ a
    obtain ⟨E,hE,k,s,hs⟩ := full_factor F K hquad n hKL hn a
    refine ⟨E g,?_⟩
    have hc := LiftedPairFactorizationR6.covariance (toGU F K hquad n)
      (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad n)
      (conjugationHom F K hquad n) (conjugation_square F K hquad n) a E hE g
    rw [hc,mul_assoc,mul_inv_cancel,mul_one]

end Feit.StandardUnitaryOuterFactorsR7
