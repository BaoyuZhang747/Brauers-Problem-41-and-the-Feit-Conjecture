import Feit.OrdinaryKernelSelectorCoordinatesR6
import Feit.MarkedUnitaryOriginalPacketR6

/-! Literal original standard SU and determinant-kernel coordinates for the
marked parabolic. The same matrices, constituent, lower character, pairing,
field and matched cover are retained. No HC or character comparison is input. -/

noncomputable section
namespace Feit.MarkedUnitaryKernelCoordinatesR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open MarkedUnitaryParabolicSupplementR6 MarkedUnitarySpecialNormalizerR6
open DeterminantRestrictionCountsR4 SelectorStabilizerGeometryR2

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

local instance finiteGU : Finite (standardGU F K hquad (2*l+v)) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance finiteSU : Finite (standardSU F K hquad (2*l+v)) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

abbrev determinant := StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (2*l+v)

theorem original_eq_comap : standardSpecialParabolic F K hquad l v =
    (standardParabolic F K hquad l v).comap (toGU F K hquad (2*l+v)) := by
  ext x
  exact special_mem_iff F K hquad l v x

def kernelParabolic : Subgroup (determinant F K hquad l v).ker :=
  (standardParabolic F K hquad l v).subgroupOf (determinant F K hquad l v).ker

def parabolicEquiv : standardSpecialParabolic F K hquad l v ≃* kernelParabolic F K hquad l v :=
  (MulEquiv.subgroupCongr (original_eq_comap F K hquad l v)).trans
    (OrdinaryKernelSubgroupCoordinatesR6.subgroupEquiv (determinant F K hquad l v)
      (toGU F K hquad (2*l+v)) (inclusion_injective F K hquad l v)
      (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (2*l+v))
      (standardParabolic F K hquad l v))

@[simp] theorem parabolicEquiv_matrix (u : standardSpecialParabolic F K hquad l v) :
    (parabolicEquiv F K hquad l v u).val.val=toGU F K hquad (2*l+v) u.val := rfl

theorem kernelParabolic_ne_top (hl : 0<l) : kernelParabolic F K hquad l v ≠ ⊤ := by
  apply OrdinaryKernelSubgroupCoordinatesR6.proper (determinant F K hquad l v)
    (toGU F K hquad (2*l+v)) (inclusion_injective F K hquad l v)
    (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (2*l+v))
    (standardParabolic F K hquad l v)
  rw [← original_eq_comap]
  exact standardSpecialParabolic_ne_top F K hquad l v hl

theorem kernelParabolic_self_normalizing (p : ℕ) [Fact p.Prime] [CharP F p] (hl : 0<l) :
    Subgroup.normalizer (kernelParabolic F K hquad l v : Set (determinant F K hquad l v).ker)=
      kernelParabolic F K hquad l v := by
  apply OrdinaryKernelSubgroupCoordinatesR6.self_normalizing (determinant F K hquad l v)
    (toGU F K hquad (2*l+v)) (inclusion_injective F K hquad l v)
    (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (2*l+v))
    (standardParabolic F K hquad l v)
  rw [← original_eq_comap]
  exact standardSpecialParabolic_self_normalizing F K hquad l v p hl

def originalLowerCharacter (beta : Irr (kernelParabolic F K hquad l v)) :
    Irr (standardSpecialParabolic F K hquad l v) :=
  VirtualFiberProduct.pullbackIrr (parabolicEquiv F K hquad l v) beta

@[simp] theorem originalLowerCharacter_apply (beta : Irr (kernelParabolic F K hquad l v))
    (u : standardSpecialParabolic F K hquad l v) :
    originalLowerCharacter F K hquad l v beta u=beta (parabolicEquiv F K hquad l v u) :=
  VirtualFiberProduct.pullbackIrr_apply _ _ _

theorem originalLowerCharacter_field (beta : Irr (kernelParabolic F K hquad l v)) :
    (originalLowerCharacter F K hquad l v beta).field=beta.field :=
  VirtualCentralizer.pullbackIrr_field _ _

variable (theta : Irr (standardSU F K hquad (2*l+v)))
  (beta : Irr (kernelParabolic F K hquad l v))

theorem original_pairing :
    characterInnerProduct (originalLowerCharacter F K hquad l v beta : standardSpecialParabolic F K hquad l v → ℂ)
      (fun u => theta u.val) =
    characterInnerProduct (beta : kernelParabolic F K hquad l v → ℂ)
      (fun u => kernelCharacter (determinant F K hquad l v) (toGU F K hquad (2*l+v))
        (inclusion_injective F K hquad l v)
        (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (2*l+v)) theta u.val) := by
  have he := VirtualFiberProduct.pairing_comp_equiv (parabolicEquiv F K hquad l v)
    (beta : kernelParabolic F K hquad l v → ℂ)
    (fun u => kernelCharacter (determinant F K hquad l v) (toGU F K hquad (2*l+v))
      (inclusion_injective F K hquad l v)
      (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (2*l+v)) theta u.val)
  have hchar : (fun u : standardSpecialParabolic F K hquad l v =>
      kernelCharacter (determinant F K hquad l v) (toGU F K hquad (2*l+v))
        (inclusion_injective F K hquad l v)
        (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (2*l+v)) theta
        (parabolicEquiv F K hquad l v u).val) = (fun u => theta u.val) := by
    funext u
    exact kernelCharacter_original _ _ _ _ theta u.val
  change characterInnerProduct (fun u => beta (parabolicEquiv F K hquad l v u)) _ = _ at he
  rw [hchar] at he
  convert he using 1
  congr 1
  funext u
  exact originalLowerCharacter_apply F K hquad l v beta u

theorem matched_original
    (Q : CyclotomicMatchedPairRealization (determinant F K hquad l v).ker
      (kernelCharacter (determinant F K hquad l v) (toGU F K hquad (2*l+v))
        (inclusion_injective F K hquad l v)
        (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (2*l+v)) theta).realization
      (automorphisms (kernelCharacter (determinant F K hquad l v) (toGU F K hquad (2*l+v))
        (inclusion_injective F K hquad l v)
        (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (2*l+v)) theta)))
    (E : kernelParabolic F K hquad l v ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient))
    (hE : ∀ u, Q.normalEquiv ⟨(E u).val,(E u).property.1⟩=u.val)
    (htrace : ∀ u, Q.pair.alpha.character (E u)=beta u) :
    ∃ Q0 : CyclotomicMatchedPairRealization (standardSU F K hquad (2*l+v))
        theta.realization (automorphisms theta),
      ∃ E0 : standardSpecialParabolic F K hquad l v ≃* (Q0.normal ⊓ Q0.lower : Subgroup Q0.ambient),
        (∀ u, Q0.normalEquiv ⟨(E0 u).val,(E0 u).property.1⟩=u.val) ∧
        (∀ u, Q0.pair.alpha.character (E0 u)=originalLowerCharacter F K hquad l v beta u) := by
  let ek := kernelEquiv (determinant F K hquad l v) (toGU F K hquad (2*l+v))
    (inclusion_injective F K hquad l v)
    (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (2*l+v))
  let Q0 := OrdinaryKernelSelectorCoordinatesR6.originalRealization
    (determinant F K hquad l v) (toGU F K hquad (2*l+v))
    (inclusion_injective F K hquad l v)
    (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (2*l+v)) theta Q
  refine ⟨Q0,(parabolicEquiv F K hquad l v).trans E,?_,?_⟩
  · intro u
    change ek.symm (Q.normalEquiv ⟨(E (parabolicEquiv F K hquad l v u)).val,
      (E (parabolicEquiv F K hquad l v u)).property.1⟩)=u.val
    rw [hE]
    exact ek.symm_apply_apply u.val
  · intro u
    change Q.pair.alpha.character (E (parabolicEquiv F K hquad l v u)) =
      originalLowerCharacter F K hquad l v beta u
    rw [originalLowerCharacter_apply]
    exact htrace (parabolicEquiv F K hquad l v u)

end Feit.MarkedUnitaryKernelCoordinatesR6
