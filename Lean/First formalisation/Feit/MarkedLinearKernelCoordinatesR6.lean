import Feit.OrdinaryKernelSelectorCoordinatesR6
import Feit.MarkedLinearParabolicNormalizerR6
import Feit.MarkedLinearParabolicProperR6

/-! The actual marked SL parabolic and the determinant-kernel parabolic
are identified on their original matrices. Self-normalization and properness
come from the proved flag geometry. A matched kernel-coordinate selector
transports to the same original SL constituent and the same lower values. -/

noncomputable section
namespace Feit.MarkedLinearKernelCoordinatesR6
open Matrix MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open DeterminantRestrictionCountsR4 OrdinaryKernelSubgroupCoordinatesR6
open SelectorStabilizerGeometryR2

variable (K : Type) [Field K] [Finite K] (l v : ℕ)

abbrev determinant : ambient K l v →* Kˣ := Matrix.GeneralLinearGroup.det

def kernelParabolic : Subgroup (determinant K l v).ker :=
  (parabolic K l v).subgroupOf (determinant K l v).ker

def parabolicEquiv : specialParabolic K l v ≃* kernelParabolic K l v :=
  subgroupEquiv (determinant K l v) Matrix.SpecialLinearGroup.toGL
    Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker K (Index l v)) (parabolic K l v)

theorem parabolicEquiv_matrix (x : specialParabolic K l v) :
    (parabolicEquiv K l v x).val.val=Matrix.SpecialLinearGroup.toGL x.val := rfl

theorem kernelParabolic_ne_top (hl : 0<l) : kernelParabolic K l v ≠ ⊤ :=
  OrdinaryKernelSubgroupCoordinatesR6.proper (determinant K l v) Matrix.SpecialLinearGroup.toGL
    Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker K (Index l v)) (parabolic K l v)
    (MarkedLinearParabolicProperR6.specialParabolic_ne_top K l v hl)

theorem kernelParabolic_self_normalizing (p : ℕ) [Fact p.Prime] [CharP K p] (hl : 0<l) :
    Subgroup.normalizer (kernelParabolic K l v : Set (determinant K l v).ker)=
      kernelParabolic K l v :=
  OrdinaryKernelSubgroupCoordinatesR6.self_normalizing (determinant K l v)
    Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker K (Index l v)) (parabolic K l v)
    (MarkedLinearParabolicNormalizerR6.specialParabolic_self_normalizing K l v p hl)

def originalLowerCharacter (beta : Irr (kernelParabolic K l v)) : Irr (specialParabolic K l v) :=
  VirtualFiberProduct.pullbackIrr (parabolicEquiv K l v) beta

theorem originalLowerCharacter_apply (beta : Irr (kernelParabolic K l v))
    (x : specialParabolic K l v) :
    originalLowerCharacter K l v beta x=beta (parabolicEquiv K l v x) :=
  VirtualFiberProduct.pullbackIrr_apply _ _ _

theorem originalLowerCharacter_field (beta : Irr (kernelParabolic K l v)) :
    (originalLowerCharacter K l v beta).field=beta.field :=
  VirtualCentralizer.pullbackIrr_field _ _

variable (theta : Irr (Matrix.SpecialLinearGroup (Index l v) K))
  (beta : Irr (kernelParabolic K l v))

theorem original_pairing :
    characterInnerProduct (originalLowerCharacter K l v beta : specialParabolic K l v → ℂ)
      ((theta : Matrix.SpecialLinearGroup (Index l v) K → ℂ) ∘ (specialParabolic K l v).subtype) =
    characterInnerProduct (beta : kernelParabolic K l v → ℂ)
      ((kernelCharacter (determinant K l v) Matrix.SpecialLinearGroup.toGL
        Matrix.SpecialLinearGroup.toGL_injective
        (GeneralLinearDeterminantQuotientR3.determinant_ker K (Index l v)) theta :
          (determinant K l v).ker → ℂ) ∘ (kernelParabolic K l v).subtype) :=
  OrdinaryKernelSubgroupCoordinatesR6.original_pairing (determinant K l v)
    Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker K (Index l v)) (parabolic K l v) theta beta

theorem matched_original
    (Q : CyclotomicMatchedPairRealization (determinant K l v).ker
      (kernelCharacter (determinant K l v) Matrix.SpecialLinearGroup.toGL
        Matrix.SpecialLinearGroup.toGL_injective
        (GeneralLinearDeterminantQuotientR3.determinant_ker K (Index l v)) theta).realization
      (automorphisms (kernelCharacter (determinant K l v) Matrix.SpecialLinearGroup.toGL
        Matrix.SpecialLinearGroup.toGL_injective
        (GeneralLinearDeterminantQuotientR3.determinant_ker K (Index l v)) theta)))
    (E : kernelParabolic K l v ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient))
    (hE : ∀ u, Q.normalEquiv ⟨(E u).val,(E u).property.1⟩=u.val)
    (htrace : ∀ u, Q.pair.alpha.character (E u)=beta u) :
    ∃ Q0 : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Index l v) K)
        theta.realization (automorphisms theta),
      ∃ E0 : specialParabolic K l v ≃* (Q0.normal ⊓ Q0.lower : Subgroup Q0.ambient),
        (∀ u, Q0.normalEquiv ⟨(E0 u).val,(E0 u).property.1⟩=u.val) ∧
        (∀ u, Q0.pair.alpha.character (E0 u)=originalLowerCharacter K l v beta u) := by
  refine ⟨OrdinaryKernelSelectorCoordinatesR6.originalRealization (determinant K l v)
    Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker K (Index l v)) theta Q,?_⟩
  exact OrdinaryKernelSelectorCoordinatesR6.matched_original (determinant K l v)
    Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker K (Index l v)) (parabolic K l v)
    theta beta Q E hE htrace

end Feit.MarkedLinearKernelCoordinatesR6
