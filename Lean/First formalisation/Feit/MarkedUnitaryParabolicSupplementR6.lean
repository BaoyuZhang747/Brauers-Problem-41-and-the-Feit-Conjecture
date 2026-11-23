import Feit.MarkedUnitarySpecialAutomorphismsR6
import Feit.ParabolicAutomorphismSupplementR6
import Feit.OrdinaryKernelSelectedPairInertiaR6
import Feit.StandardUnitaryFullPairSupplementR3

/-! The actual marked unitary parabolic supplies the full subgroup supplement.
The Hermitian isometry determines the coefficient correction, and literal
generator lifts discharge factorization. Full generation retains the old
precise KL, perfectness, simple central quotient and rank hypotheses. -/

noncomputable section
namespace Feit.MarkedUnitaryParabolicSupplementR6
open MarkedUnitaryHyperbolicFormR6 MarkedUnitaryDeterminantR6
open MarkedUnitarySpecialNormalizerR6 MarkedUnitarySpecialAutomorphismsR6
open MarkedUnitaryStandardAutomorphismsR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (l v : ℕ)

local instance : Finite (standardGU F K hquad (2*l+v)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (2*l+v)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def standardParabolic : Subgroup (standardGU F K hquad (2*l+v)) :=
  (MarkedUnitaryInternalParabolicR6.parabolic F K hquad l v).map
    (standardEquiv F K hquad l v).toMonoidHom

theorem special_mem_iff (g : standardSU F K hquad (2*l+v)) :
    g ∈ standardSpecialParabolic F K hquad l v ↔
      toGU F K hquad (2*l+v) g ∈ standardParabolic F K hquad l v := by
  obtain ⟨u,rfl⟩ := (specialEquiv F K hquad l v).surjective g
  change specialEquiv F K hquad l v u ∈
    (specialParabolic F K hquad l v).map (specialEquiv F K hquad l v).toMonoidHom ↔
    standardEquiv F K hquad l v u.val ∈
      (MarkedUnitaryInternalParabolicR6.parabolic F K hquad l v).map
        (standardEquiv F K hquad l v).toMonoidHom
  apply (Subgroup.mem_map_iff_mem (f := (specialEquiv F K hquad l v).toMonoidHom)
    (specialEquiv F K hquad l v).injective).trans
  change u.val ∈ MarkedUnitaryInternalParabolicR6.parabolic F K hquad l v ↔ _
  exact (Subgroup.mem_map_iff_mem (f := (standardEquiv F K hquad l v).toMonoidHom)
    (standardEquiv F K hquad l v).injective).symm

theorem cover (hl : 0 < l) (g : standardGU F K hquad (2*l+v)) :
    ∃ s : standardSU F K hquad (2*l+v), ∃ t : standardParabolic F K hquad l v,
      g = toGU F K hquad (2*l+v) s * t.val := by
  obtain ⟨s,t,he⟩ := MarkedUnitaryInternalParabolicR6.cover F K hquad l v hl
    ((standardEquiv F K hquad l v).symm g)
  refine ⟨specialEquiv F K hquad l v s,
    ⟨standardEquiv F K hquad l v t.val, ⟨t.val,t.property,rfl⟩⟩,?_⟩
  have h := congrArg (standardEquiv F K hquad l v) he
  change g = standardEquiv F K hquad l v s.val * standardEquiv F K hquad l v t.val
  simpa only [MulEquiv.apply_symm_apply,map_mul] using h

theorem inclusion_injective : Function.Injective (toGU F K hquad (2*l+v)) := by
  intro x y he
  apply Subtype.ext
  exact congrArg (fun z : standardGU F K hquad (2*l+v) => z.val) he

def conjugation : standardGU F K hquad (2*l+v) →* MulAut (standardSU F K hquad (2*l+v)) :=
  OrdinaryKernelSelectedPairInertiaR6.conjugationHom
    (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (2*l+v))
    (toGU F K hquad (2*l+v)) (inclusion_injective F K hquad l v)
    (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (2*l+v))

theorem conjugation_square (g : standardGU F K hquad (2*l+v))
    (x : standardSU F K hquad (2*l+v)) :
    toGU F K hquad (2*l+v) (conjugation F K hquad l v g x) =
      g * toGU F K hquad (2*l+v) x * g⁻¹ :=
  OrdinaryKernelSelectedPairInertiaR6.conjugation_original _ _ _ _ g x

theorem conjugation_eq (g : standardGU F K hquad (2*l+v)) :
    conjugation F K hquad l v g = StandardSpecialUnitaryAutomorphismsR3.conjugation
      F K hquad (2*l+v) g := by
  apply MulEquiv.ext
  intro x
  apply inclusion_injective F K hquad l v
  rw [conjugation_square]
  rfl

theorem parabolic_conjugation (g : standardParabolic F K hquad l v) :
    conjugation F K hquad l v g.val ∈
      BKNT.subgroupAutomorphisms (standardSpecialParabolic F K hquad l v) := by
  intro x
  rw [special_mem_iff, special_mem_iff, conjugation_square]
  constructor
  · intro hx
    have h := (standardParabolic F K hquad l v).mul_mem
      ((standardParabolic F K hquad l v).mul_mem
        ((standardParabolic F K hquad l v).inv_mem g.property) hx) g.property
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using h
  · intro hx
    exact (standardParabolic F K hquad l v).mul_mem
      ((standardParabolic F K hquad l v).mul_mem g.property hx)
      ((standardParabolic F K hquad l v).inv_mem g.property)

theorem generators_lift_factor (α : MulAut (standardSU F K hquad (2*l+v)))
    (hα : α ∈ StandardSpecialUnitaryAutomorphismsR3.generators F K hquad (2*l+v)) :
    LiftedPairFactorizationR6.HasLiftPairFactor (toGU F K hquad (2*l+v))
      (conjugation F K hquad l v)
      (BKNT.subgroupAutomorphisms (standardSpecialParabolic F K hquad l v)) α := by
  rcases hα with ⟨g,rfl⟩ | ⟨τ,rfl⟩
  · refine ⟨MulAut.conj g, ?_, g, 1, ?_⟩
    · intro x
      rfl
    · simp only [Subgroup.coe_one, mul_one, conjugation_eq]
  · refine ⟨StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad (2*l+v) τ,
      ?_, (correctionInGU F K hquad l v τ)⁻¹,
      ⟨standardSpecialAutomorphism F K hquad l v τ, ?_⟩, ?_⟩
    · intro x
      rfl
    · exact standardSpecialParabolic_mem_iff F K hquad l v τ
    · change StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad (2*l+v) τ =
        conjugation F K hquad l v ((correctionInGU F K hquad l v τ)⁻¹) *
          standardSpecialAutomorphism F K hquad l v τ
      rw [map_inv, conjugation_eq, standardSpecialAutomorphism_semilinear]
      change StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad (2*l+v) τ =
        (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad (2*l+v)
          (correctionInGU F K hquad l v τ))⁻¹ *
        (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad (2*l+v)
          (correctionInGU F K hquad l v τ) *
          StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad (2*l+v) τ)
      exact (inv_mul_cancel_left _ _).symm

theorem generated_subgroup_factor (hl : 0 < l)
    (α : MulAut (standardSU F K hquad (2*l+v)))
    (hα : α ∈ StandardSpecialUnitaryAutomorphismsR3.generated F K hquad (2*l+v)) :
    ∃ n : standardSU F K hquad (2*l+v),
      ∃ b : BKNT.subgroupAutomorphisms (standardSpecialParabolic F K hquad l v),
        α = MulAut.conj n * b.val :=
  ParabolicAutomorphismSupplementR6.generated_inner_subgroup_factor
    (toGU F K hquad (2*l+v)) (inclusion_injective F K hquad l v)
    (conjugation F K hquad l v) (conjugation_square F K hquad l v)
    (standardSpecialParabolic F K hquad l v) (standardParabolic F K hquad l v)
    (cover F K hquad l v hl) (parabolic_conjugation F K hquad l v)
    (StandardSpecialUnitaryAutomorphismsR3.generators F K hquad (2*l+v))
    (generators_lift_factor F K hquad l v) α hα

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad (2*l+v))]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (2*l+v))]

include hKL in
theorem full_subgroup_factor (hl : 0 < l) (hn : 3 ≤ 2*l+v)
    (α : MulAut (standardSU F K hquad (2*l+v))) :
    ∃ n : standardSU F K hquad (2*l+v),
      ∃ b : BKNT.subgroupAutomorphisms (standardSpecialParabolic F K hquad l v),
        α = MulAut.conj n * b.val := by
  apply generated_subgroup_factor F K hquad l v hl α
  rw [StandardUnitaryFullPairSupplementR3.generated_eq_top hKL F K hquad (2*l+v) hn]
  trivial

end Feit.MarkedUnitaryParabolicSupplementR6
