import Feit.SignedHermitianStringCoefficientsR2
import Feit.FiniteFieldPowerIndexR3

/-! Every actual norm-one scalar is a/σ(a) for an actual unit of the
quadratic field. The exceptional value -1 uses the existing constructed
nonzero skew coefficient, so characteristic two is included. -/

noncomputable section
namespace Feit.QuadraticUnitRatioR6
open QuadraticFiniteFieldTraceOneR2 SignedHermitianStringCoefficientsR2
open CenteredUnitaryScalarCentralizerR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2)

theorem exists_unit_ratio (x : normOneUnits F K hquad) :
    ∃ a : Kˣ, (a:K)/sigma F K hquad (a:K)=(x.val:K) := by
  have hx : sigma F K hquad (x.val:K)*(x.val:K)=1 :=
    (mem_normOneUnits F K hquad x.val).mp x.property
  by_cases he : (x.val:K)=-1
  · refine ⟨Units.mk0 (skewCoefficient F K hquad) (skewCoefficient_ne_zero F K hquad),?_⟩
    change skewCoefficient F K hquad / sigma F K hquad (skewCoefficient F K hquad)=(x.val:K)
    rw [skewCoefficient_sigma,he]
    simp [skewCoefficient_ne_zero F K hquad]
  · have hn : (1:K)+(x.val:K)≠0 := by
      intro hh
      apply he
      linear_combination hh
    refine ⟨Units.mk0 (1+(x.val:K)) hn,?_⟩
    change (1+(x.val:K))/sigma F K hquad (1+(x.val:K))=(x.val:K)
    apply (div_eq_iff (by simpa only [map_zero] using (sigma F K hquad).injective.ne hn)).mpr
    rw [map_add,map_one]
    linear_combination -hx

end Feit.QuadraticUnitRatioR6
