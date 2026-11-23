import Feit.MarkedUnitaryStandardNormalizerR6
import Feit.RetainedParabolicLiftR6
import Feit.PCoreQuotientAutomorphismsR6

/-! The actual SU supplement retains an ambient GU lift, its restriction
to the original transported parabolic, and the induced automorphism of
the actual paired Levi quotient. -/

noncomputable section
namespace Feit.MarkedUnitaryRetainedLiftR6
open MarkedUnitaryHyperbolicFormR6 MarkedUnitarySpecialNormalizerR6
open MarkedUnitaryParabolicSupplementR6 MarkedUnitaryLeviFactorsR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

local instance : Finite (standardSU F K hquad (2*l+v)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def standardToFlag : standardParabolic F K hquad l v ≃*
    MarkedUnitaryFlagR6.parabolic F K hquad l v :=
  ((MarkedUnitaryInternalParabolicR6.parabolic F K hquad l v).equivMapOfInjective
    (standardEquiv F K hquad l v).toMonoidHom (standardEquiv F K hquad l v).injective).symm.trans
      (MarkedUnitaryInternalParabolicR6.parabolicEquiv F K hquad l v)

def standardProjection : standardParabolic F K hquad l v →* unitaryLevi F K hquad l v :=
  (MarkedUnitaryParabolicProjectionR6.leviProjection F K hquad l v).comp
    (standardToFlag F K hquad l v).toMonoidHom

theorem standardProjection_surjective : Function.Surjective (standardProjection F K hquad l v) :=
  (MarkedUnitaryParabolicProjectionR6.leviProjection_surjective F K hquad l v).comp
    (standardToFlag F K hquad l v).surjective

variable (p : ℕ) [Fact p.Prime] [CharP F p] (hl : 0<l)
  (b : BKNT.subgroupAutomorphisms (standardSpecialParabolic F K hquad l v))
  (E : MulAut (standardGU F K hquad (2*l+v)))
  (hE : ∀ x, E (toGU F K hquad (2*l+v) x)=toGU F K hquad (2*l+v) (b.val x))

include p hl hE in
theorem parabolic_mem_iff (g : standardGU F K hquad (2*l+v)) :
    E g ∈ standardParabolic F K hquad l v ↔ g ∈ standardParabolic F K hquad l v := by
  have h := RetainedParabolicLiftR6.normalizer_mem_iff
    (toGU F K hquad (2*l+v)) (standardSpecialParabolic F K hquad l v) b E hE g
  rw [MarkedUnitaryStandardNormalizerR6.standardSpecialImage_normalizer F K hquad l v p hl] at h
  exact h

def parabolicAutomorphism : MulAut (standardParabolic F K hquad l v) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ E (parabolic_mem_iff F K hquad l v p hl b E hE)

theorem parabolicAutomorphism_val (g : standardParabolic F K hquad l v) :
    (parabolicAutomorphism F K hquad l v p hl b E hE g).val=E g.val := rfl

def flagAutomorphism : MulAut (MarkedUnitaryFlagR6.parabolic F K hquad l v) :=
  ((standardToFlag F K hquad l v).symm.trans
    (parabolicAutomorphism F K hquad l v p hl b E hE)).trans
      (standardToFlag F K hquad l v)

theorem flagAutomorphism_square (g : standardParabolic F K hquad l v) :
    flagAutomorphism F K hquad l v p hl b E hE (standardToFlag F K hquad l v g)=
      standardToFlag F K hquad l v (parabolicAutomorphism F K hquad l v p hl b E hE g) := by
  change standardToFlag F K hquad l v (parabolicAutomorphism F K hquad l v p hl b E hE
    ((standardToFlag F K hquad l v).symm (standardToFlag F K hquad l v g)))=_
  rw [MulEquiv.symm_apply_apply]

def leviAutomorphism : MulAut (unitaryLevi F K hquad l v) :=
  PCoreQuotientAutomorphismsR6.descendedAut p
    (MarkedUnitaryParabolicProjectionR6.leviProjection F K hquad l v)
    (MarkedUnitaryParabolicProjectionR6.leviProjection_surjective F K hquad l v)
    (MarkedUnitaryPCoreR6.parabolic_pCore F K hquad l v p)
    (flagAutomorphism F K hquad l v p hl b E hE)

theorem projection_square (g : standardParabolic F K hquad l v) :
    standardProjection F K hquad l v (parabolicAutomorphism F K hquad l v p hl b E hE g)=
      leviAutomorphism F K hquad l v p hl b E hE (standardProjection F K hquad l v g) := by
  have he := PCoreQuotientAutomorphismsR6.descendedAut_projection p
    (MarkedUnitaryParabolicProjectionR6.leviProjection F K hquad l v)
    (MarkedUnitaryParabolicProjectionR6.leviProjection_surjective F K hquad l v)
    (MarkedUnitaryPCoreR6.parabolic_pCore F K hquad l v p)
    (flagAutomorphism F K hquad l v p hl b E hE) (standardToFlag F K hquad l v g)
  rw [flagAutomorphism_square] at he
  exact he.symm

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad (2*l+v))]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (2*l+v))]

include p hl hKL in
theorem full_lift_factor (hn : 3 ≤ 2*l+v) (a : MulAut (standardSU F K hquad (2*l+v))) :
    ∃ n : standardSU F K hquad (2*l+v),
      ∃ b : BKNT.subgroupAutomorphisms (standardSpecialParabolic F K hquad l v), a=MulAut.conj n*b.val ∧
      ∃ E : MulAut (standardGU F K hquad (2*l+v)),
        (∀ x, E (toGU F K hquad (2*l+v) x)=toGU F K hquad (2*l+v) (b.val x)) ∧
      ∃ EP : MulAut (standardParabolic F K hquad l v), (∀ t, (EP t).val=E t.val) ∧
      ∃ EL : MulAut (unitaryLevi F K hquad l v),
        ∀ t, standardProjection F K hquad l v (EP t)=EL (standardProjection F K hquad l v t) := by
  have ha : a ∈ StandardSpecialUnitaryAutomorphismsR3.generated F K hquad (2*l+v) := by
    rw [StandardUnitaryFullPairSupplementR3.generated_eq_top hKL F K hquad (2*l+v) hn]
    trivial
  obtain ⟨n,b,hab,E,hE⟩ := RetainedParabolicLiftR6.generated_inner_subgroup_lift_factor
    (toGU F K hquad (2*l+v)) (inclusion_injective F K hquad l v)
    (conjugation F K hquad l v) (conjugation_square F K hquad l v)
    (standardSpecialParabolic F K hquad l v) (standardParabolic F K hquad l v)
    (cover F K hquad l v hl) (parabolic_conjugation F K hquad l v)
    (StandardSpecialUnitaryAutomorphismsR3.generators F K hquad (2*l+v))
    (generators_lift_factor F K hquad l v) a ha
  exact ⟨n,b,hab,E,hE,parabolicAutomorphism F K hquad l v p hl b E hE,
    parabolicAutomorphism_val F K hquad l v p hl b E hE,leviAutomorphism F K hquad l v p hl b E hE,
    projection_square F K hquad l v p hl b E hE⟩

end Feit.MarkedUnitaryRetainedLiftR6
