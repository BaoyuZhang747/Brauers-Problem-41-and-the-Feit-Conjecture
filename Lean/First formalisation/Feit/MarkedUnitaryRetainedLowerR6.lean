import Feit.MarkedUnitaryStandardLowerProjectionR6
import Feit.RetainedLowerProjectionR6

/-! The actual retained standard GU lift preserves the original SU
intersection and the determinant-one subgroup of the actual paired Levi. -/

noncomputable section
namespace Feit.MarkedUnitaryRetainedLowerR6
open MarkedUnitaryParabolicSupplementR6 MarkedUnitarySpecialNormalizerR6
open MarkedUnitaryRetainedLiftR6 MarkedUnitaryLeviFactorsR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

local instance : Finite (standardSU F K hquad (2*l+v)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardGU F K hquad (2*l+v)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (b : BKNT.subgroupAutomorphisms (standardSpecialParabolic F K hquad l v))
  (E : MulAut (standardGU F K hquad (2*l+v)))
  (hE : ∀ x, E (toGU F K hquad (2*l+v) x)=toGU F K hquad (2*l+v) (b.val x))
  (EP : MulAut (standardParabolic F K hquad l v)) (hEP : ∀ t, (EP t).val=E t.val)
  (EL : MulAut (unitaryLevi F K hquad l v))
  (hsquare : ∀ t, standardProjection F K hquad l v (EP t)=EL (standardProjection F K hquad l v t))

include hE hEP in
theorem lower_parabolic_mem_iff (t : standardParabolic F K hquad l v) :
    EP t ∈ (toGU F K hquad (2*l+v)).range.subgroupOf (standardParabolic F K hquad l v) ↔
      t ∈ (toGU F K hquad (2*l+v)).range.subgroupOf (standardParabolic F K hquad l v) :=
  RetainedLowerProjectionR6.lower_parabolic_mem_iff (toGU F K hquad (2*l+v))
    (standardSpecialParabolic F K hquad l v) b E hE (standardParabolic F K hquad l v) EP hEP t

include hE hEP hsquare in
theorem lower_levi_mem_iff (y : unitaryLevi F K hquad l v) :
    EL y ∈ MarkedUnitaryDeterminantR6.leviSpecial F K hquad l v ↔
      y ∈ MarkedUnitaryDeterminantR6.leviSpecial F K hquad l v :=
  RetainedLowerProjectionR6.lower_levi_mem_iff (toGU F K hquad (2*l+v))
    (standardSpecialParabolic F K hquad l v) b E hE (standardParabolic F K hquad l v) EP hEP
    (standardProjection F K hquad l v) EL hsquare (MarkedUnitaryDeterminantR6.leviSpecial F K hquad l v)
    (MarkedUnitaryStandardLowerProjectionR6.standardLower_image F K hquad l v) y

end Feit.MarkedUnitaryRetainedLowerR6
