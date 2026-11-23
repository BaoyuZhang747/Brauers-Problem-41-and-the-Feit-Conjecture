import Feit.MarkedLinearStandardActionsR6
import Feit.MarkedUnitaryRetainedLiftR6

/-! Transported hyperbolic coefficient actions form the genuine standard
action subgroup in GU. Every element retains one actual field automorphism. -/

noncomputable section
namespace Feit.MarkedUnitaryStandardActionsR6
open MarkedUnitaryHyperbolicFormR6 MarkedUnitaryAutomorphismsR6
open MarkedUnitaryStandardAutomorphismsR6 MarkedUnitarySpecialAutomorphismsR6
open MarkedUnitaryParabolicSupplementR6 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3 MarkedUnitarySpecialNormalizerR6

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

local instance : Finite (standardSU F K hquad (2*l+v)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

theorem standard_apply (τ : K ≃+* K) (g : hyperbolicGU F K hquad l v) :
    standardAutomorphism F K hquad l v τ (standardEquiv F K hquad l v g)=
      standardEquiv F K hquad l v (coefficientAutomorphism F K hquad l v τ g) := by
  change standardEquiv F K hquad l v (coefficientAutomorphism F K hquad l v τ
    ((standardEquiv F K hquad l v).symm (standardEquiv F K hquad l v g)))=_
  rw [MulEquiv.symm_apply_apply]

theorem standard_refl : standardAutomorphism F K hquad l v (RingEquiv.refl K)=1 := by
  apply MulEquiv.ext
  intro x
  obtain ⟨g,rfl⟩ := (standardEquiv F K hquad l v).surjective x
  rw [standard_apply]
  change standardEquiv F K hquad l v (coefficientAutomorphism F K hquad l v (RingEquiv.refl K) g)=
    standardEquiv F K hquad l v g
  apply congrArg
  apply Subtype.ext
  apply Units.ext
  rfl

theorem standard_comp (τ σ : K ≃+* K) :
    standardAutomorphism F K hquad l v τ*standardAutomorphism F K hquad l v σ=
      standardAutomorphism F K hquad l v (σ.trans τ) := by
  apply MulEquiv.ext
  intro x
  obtain ⟨g,rfl⟩ := (standardEquiv F K hquad l v).surjective x
  change standardAutomorphism F K hquad l v τ
    (standardAutomorphism F K hquad l v σ (standardEquiv F K hquad l v g))=_
  rw [standard_apply,standard_apply,standard_apply]
  apply congrArg
  apply Subtype.ext
  apply Units.ext
  rfl

theorem standard_inv (τ : K ≃+* K) :
    (standardAutomorphism F K hquad l v τ)⁻¹=standardAutomorphism F K hquad l v τ.symm := by
  apply inv_eq_of_mul_eq_one_left
  rw [standard_comp]
  have he : τ.trans τ.symm=RingEquiv.refl K := by ext x; exact τ.symm_apply_apply x
  rw [he,standard_refl]

def standardActions : Subgroup (MulAut (standardGU F K hquad (2*l+v))) where
  carrier := fun s => ∃ τ : K ≃+* K, s=standardAutomorphism F K hquad l v τ
  one_mem' := ⟨RingEquiv.refl K,(standard_refl F K hquad l v).symm⟩
  mul_mem' := by
    rintro s t ⟨τ,rfl⟩ ⟨σ,rfl⟩
    exact ⟨σ.trans τ,standard_comp F K hquad l v τ σ⟩
  inv_mem' := by
    rintro s ⟨τ,rfl⟩
    exact ⟨τ.symm,standard_inv F K hquad l v τ⟩

theorem normal_form (s : standardActions F K hquad l v) :
    ∃ τ : K ≃+* K, s.val=standardAutomorphism F K hquad l v τ := s.property

theorem coefficients_mem (τ : K ≃+* K) :
    standardAutomorphism F K hquad l v τ ∈ standardActions F K hquad l v := ⟨τ,rfl⟩

theorem parabolic_mem_iff (s : standardActions F K hquad l v)
    (x : standardGU F K hquad (2*l+v)) :
    s.val x ∈ standardParabolic F K hquad l v ↔ x ∈ standardParabolic F K hquad l v := by
  obtain ⟨τ,hs⟩ := s.property
  obtain ⟨g,rfl⟩ := (standardEquiv F K hquad l v).surjective x
  rw [hs,standard_apply]
  change standardEquiv F K hquad l v (coefficientAutomorphism F K hquad l v τ g) ∈
    (MarkedUnitaryInternalParabolicR6.parabolic F K hquad l v).map
      (standardEquiv F K hquad l v).toMonoidHom ↔
    standardEquiv F K hquad l v g ∈
    (MarkedUnitaryInternalParabolicR6.parabolic F K hquad l v).map
      (standardEquiv F K hquad l v).toMonoidHom
  have hleft : standardEquiv F K hquad l v (coefficientAutomorphism F K hquad l v τ g) ∈
      (MarkedUnitaryInternalParabolicR6.parabolic F K hquad l v).map
        (standardEquiv F K hquad l v).toMonoidHom ↔
      coefficientAutomorphism F K hquad l v τ g ∈ MarkedUnitaryInternalParabolicR6.parabolic F K hquad l v :=
    Subgroup.mem_map_iff_mem (f := (standardEquiv F K hquad l v).toMonoidHom)
      (standardEquiv F K hquad l v).injective
  have hright : standardEquiv F K hquad l v g ∈
      (MarkedUnitaryInternalParabolicR6.parabolic F K hquad l v).map
        (standardEquiv F K hquad l v).toMonoidHom ↔
      g ∈ MarkedUnitaryInternalParabolicR6.parabolic F K hquad l v :=
    Subgroup.mem_map_iff_mem (f := (standardEquiv F K hquad l v).toMonoidHom)
      (standardEquiv F K hquad l v).injective
  apply hleft.trans
  apply Iff.trans _ hright.symm
  exact coefficients_parabolic_iff F K hquad l v τ g.val

theorem standard_toGU (τ : K ≃+* K) (x : standardSU F K hquad (2*l+v)) :
    standardAutomorphism F K hquad l v τ (toGU F K hquad (2*l+v) x)=
      toGU F K hquad (2*l+v) (standardSpecialAutomorphism F K hquad l v τ x) := by
  rw [standardAutomorphism_semilinear,standardSpecialAutomorphism_semilinear]
  apply Subtype.ext
  rfl

theorem specialImage_mem_iff (s : standardActions F K hquad l v)
    (x : standardGU F K hquad (2*l+v)) :
    s.val x ∈ (toGU F K hquad (2*l+v)).range ↔ x ∈ (toGU F K hquad (2*l+v)).range := by
  obtain ⟨τ,hs⟩ := s.property
  rw [hs]
  let b : BKNT.subgroupAutomorphisms (standardSpecialParabolic F K hquad l v) :=
    ⟨standardSpecialAutomorphism F K hquad l v τ,standardSpecialParabolic_mem_iff F K hquad l v τ⟩
  exact RetainedParabolicLiftR6.range_mem_iff (toGU F K hquad (2*l+v))
    (standardSpecialParabolic F K hquad l v) b (standardAutomorphism F K hquad l v τ)
    (standard_toGU F K hquad l v τ) x

end Feit.MarkedUnitaryStandardActionsR6
