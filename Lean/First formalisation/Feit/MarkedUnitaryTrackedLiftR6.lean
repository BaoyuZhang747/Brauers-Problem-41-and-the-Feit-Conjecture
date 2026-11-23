import Feit.MarkedUnitaryStandardActionsR6
import Feit.TrackedParabolicLiftR6

/-! The chosen SU factor retains genuine ambient inner/field provenance,
including the exact Hermitian coordinate correction. -/

noncomputable section
namespace Feit.MarkedUnitaryTrackedLiftR6
open MarkedUnitaryParabolicSupplementR6 MarkedUnitaryStandardActionsR6
open MarkedUnitaryStandardAutomorphismsR6 MarkedUnitarySpecialNormalizerR6
open MarkedUnitaryRetainedLiftR6 MarkedUnitaryLeviFactorsR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

local instance : Finite (standardSU F K hquad (2*l+v)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def ambientActions : Subgroup (MulAut (standardGU F K hquad (2*l+v))) :=
  (MulAut.conj : standardGU F K hquad (2*l+v) →*
    MulAut (standardGU F K hquad (2*l+v))).range ⊔ standardActions F K hquad l v

theorem inner_mem (g : standardGU F K hquad (2*l+v)) :
    MulAut.conj g ∈ ambientActions F K hquad l v :=
  (show (MulAut.conj : standardGU F K hquad (2*l+v) →*
    MulAut (standardGU F K hquad (2*l+v))).range ≤ ambientActions F K hquad l v
      from le_sup_left) ⟨g,rfl⟩

theorem standard_mem (s : standardActions F K hquad l v) :
    s.val ∈ ambientActions F K hquad l v :=
  (show standardActions F K hquad l v ≤ ambientActions F K hquad l v from le_sup_right) s.property

theorem raw_coefficients_mem (τ : K ≃+* K) :
    StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad (2*l+v) τ ∈
      ambientActions F K hquad l v := by
  have he : StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad (2*l+v) τ =
      MulAut.conj ((correctionInGU F K hquad l v τ)⁻¹)*standardAutomorphism F K hquad l v τ := by
    rw [standardAutomorphism_semilinear,map_inv]
    change _=(MulAut.conj (correctionInGU F K hquad l v τ))⁻¹*
      (MulAut.conj (correctionInGU F K hquad l v τ)*
        StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad (2*l+v) τ)
    exact (inv_mul_cancel_left _ _).symm
  rw [he]
  exact (ambientActions F K hquad l v).mul_mem (inner_mem F K hquad l v _)
    (standard_mem F K hquad l v ⟨_,coefficients_mem F K hquad l v τ⟩)

theorem generator_tracked (a : MulAut (standardSU F K hquad (2*l+v)))
    (ha : a ∈ StandardSpecialUnitaryAutomorphismsR3.generators F K hquad (2*l+v)) :
    LiftedPairFactorizationR6.HasLiftPairFactor (toGU F K hquad (2*l+v))
      (conjugation F K hquad l v) (BKNT.subgroupAutomorphisms
        (standardSpecialParabolic F K hquad l v)) a ∧
    ∃ E : ambientActions F K hquad l v, ∀ x,
      E.val (toGU F K hquad (2*l+v) x)=toGU F K hquad (2*l+v) (a x) := by
  refine ⟨generators_lift_factor F K hquad l v a ha,?_⟩
  rcases ha with ⟨g,rfl⟩ | ⟨τ,rfl⟩
  · exact ⟨⟨MulAut.conj g,inner_mem F K hquad l v g⟩,fun _ => rfl⟩
  · exact ⟨⟨StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad (2*l+v) τ,
      raw_coefficients_mem F K hquad l v τ⟩,fun _ => rfl⟩

variable (p : ℕ) [Fact p.Prime] [CharP F p]
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad (2*l+v))]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (2*l+v))]

include p hKL in
theorem full_tracked_factor (hl : 0<l) (hn : 3≤2*l+v)
    (a : MulAut (standardSU F K hquad (2*l+v))) :
    ∃ n : standardSU F K hquad (2*l+v),
      ∃ b : BKNT.subgroupAutomorphisms (standardSpecialParabolic F K hquad l v), a=MulAut.conj n*b.val ∧
      ∃ E : ambientActions F K hquad l v,
        (∀ x, E.val (toGU F K hquad (2*l+v) x)=toGU F K hquad (2*l+v) (b.val x)) ∧
      ∃ EP : MulAut (standardParabolic F K hquad l v), (∀ t, (EP t).val=E.val t.val) ∧
      ∃ EL : MulAut (unitaryLevi F K hquad l v),
        ∀ t, standardProjection F K hquad l v (EP t)=EL (standardProjection F K hquad l v t) := by
  have ha : a ∈ StandardSpecialUnitaryAutomorphismsR3.generated F K hquad (2*l+v) := by
    rw [StandardUnitaryFullPairSupplementR3.generated_eq_top hKL F K hquad (2*l+v) hn]
    trivial
  have ht := TrackedParabolicLiftR6.tracked_of_generators (toGU F K hquad (2*l+v))
    (inclusion_injective F K hquad l v) (conjugation F K hquad l v) (conjugation_square F K hquad l v)
    (standardSpecialParabolic F K hquad l v) (ambientActions F K hquad l v)
    (StandardSpecialUnitaryAutomorphismsR3.generators F K hquad (2*l+v))
    (generator_tracked F K hquad l v) a ha
  obtain ⟨n,b,hab,E,hE⟩ := TrackedParabolicLiftR6.inner_subgroup_tracked_factor
    (toGU F K hquad (2*l+v)) (inclusion_injective F K hquad l v)
    (conjugation F K hquad l v) (conjugation_square F K hquad l v)
    (standardSpecialParabolic F K hquad l v) (ambientActions F K hquad l v)
    (standardParabolic F K hquad l v) (cover F K hquad l v hl)
    (parabolic_conjugation F K hquad l v) (inner_mem F K hquad l v) a ht
  exact ⟨n,b,hab,E,hE,parabolicAutomorphism F K hquad l v p hl b E.val hE,
    parabolicAutomorphism_val F K hquad l v p hl b E.val hE,
    leviAutomorphism F K hquad l v p hl b E.val hE,
    projection_square F K hquad l v p hl b E.val hE⟩

end Feit.MarkedUnitaryTrackedLiftR6
