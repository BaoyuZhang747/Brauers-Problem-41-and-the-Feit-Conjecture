import Feit.MarkedUnitaryStandardInflationPacketsR6
import Feit.MarkedUnitaryDeterminantSurjectionR6
import Feit.ModularCyclicCliffordClassification

/-! Standard GU packet geometry: the literal determinant kernel, actual
parabolic projection, determinant-one restricted projection and product cover.
All cyclicity and projection facts are derived from the original matrices. -/

noncomputable section
namespace Feit.MarkedUnitaryStandardPacketGeometryR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open MarkedUnitaryParabolicSupplementR6 MarkedUnitaryRetainedLiftR6
open MarkedUnitaryLeviFactorsR6 MarkedUnitaryDeterminantR6
open StandardUnitaryDeterminantQuotientR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

abbrev special : Subgroup (standardGU F K hquad (2*l+v)) :=
  (determinantHom F K hquad (2*l+v)).ker

abbrev parabolicSpecial : Subgroup (standardParabolic F K hquad l v) :=
  (special F K hquad l v).subgroupOf (standardParabolic F K hquad l v)

def lowerProjection : parabolicSpecial F K hquad l v →* leviSpecial F K hquad l v :=
  ((standardProjection F K hquad l v).comp (parabolicSpecial F K hquad l v).subtype).codRestrict _
    (fun g => by
      rw [← MarkedUnitaryStandardLowerProjectionR6.standardLower_image F K hquad l v]
      refine ⟨g.val,?_,rfl⟩
      change g.val.val ∈ specialImage F K hquad (2*l+v)
      rw [← determinantHom_ker F K hquad (2*l+v)]
      exact g.property)

@[simp] theorem lowerProjection_square (g : parabolicSpecial F K hquad l v) :
    (lowerProjection F K hquad l v g).val=standardProjection F K hquad l v g.val := rfl

theorem lowerProjection_surjective : Function.Surjective (lowerProjection F K hquad l v) := by
  intro g
  obtain ⟨u,hu⟩ := MarkedUnitaryStandardInflationPacketsR6.lowerProjection_surjective F K hquad l v g
  refine ⟨⟨u.val,?_⟩,?_⟩
  · change u.val.val∈(determinantHom F K hquad (2*l+v)).ker
    rw [determinantHom_ker]
    exact u.property
  · apply Subtype.ext
    exact congrArg Subtype.val hu

theorem ambient_quotient_cyclic : IsCyclic (standardGU F K hquad (2*l+v) ⧸ special F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  let e := QuotientGroup.quotientKerEquivRange (determinantHom F K hquad (2*l+v))
  exact isCyclic_of_injective e.toMonoidHom e.injective

attribute [local instance] ambient_quotient_cyclic

theorem parabolic_quotient_cyclic :
    IsCyclic (standardParabolic F K hquad l v ⧸ parabolicSpecial F K hquad l v) :=
  ModularCyclicCliffordClassification.intermediate_quotient_cyclic
    (special F K hquad l v) (standardParabolic F K hquad l v)

theorem levi_quotient_cyclic : IsCyclic (unitaryLevi F K hquad l v ⧸ leviSpecial F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  let e := QuotientGroup.quotientKerEquivRange (leviDet F K hquad l v)
  exact isCyclic_of_injective e.toMonoidHom e.injective

theorem product_cover (hl : 0<l) (g : standardGU F K hquad (2*l+v)) :
    ∃ s : special F K hquad l v, ∃ t : standardParabolic F K hquad l v, g=s.val*t.val := by
  obtain ⟨s,t,he⟩ := MarkedUnitaryParabolicSupplementR6.cover F K hquad l v hl g
  exact ⟨⟨toGU F K hquad (2*l+v) s,determinantHom_toGU F K hquad (2*l+v) s⟩,t,he⟩

end Feit.MarkedUnitaryStandardPacketGeometryR6
