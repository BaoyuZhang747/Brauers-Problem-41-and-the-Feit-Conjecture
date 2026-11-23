import Feit.SourceLinearRationalWeightSubgroupR6
import Feit.SourceUnitaryRationalSubgroupR6
import Feit.SpecialLinearStrictSchemeNormalizerR8
import Feit.WeightCentralizerReindexR6

/-! The original rational regular Levi acts on the SAME conjugated radical.
The weights are the original arbitrary weights, so the no-pure-graph branch
does not acquire a graph-stable weight premise. The full GL/GU matrices act;
their scalar action is trivial as a scheme map over every base algebra. -/
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
open CategoryTheory AlgebraicGeometry Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SourceRegularLeviRadicalActionR36
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open FiniteFieldFixedMatricesR3 SchemeAutomorphismNormalizerR8
open SpecialLinearInnerGraphSchemeR8

namespace Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0 < n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (w : Index L (scalarFrobenius F L) d n lam → ℤ)
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang w
local notation "idx" => SourceLinearFixedReindexR6.indexEquiv F L d n lam
local notation "WF" => w ∘ (idx).symm
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)
local notation "U" => SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) WF
local notation "inc" => SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion L (Fin n) WF C0

theorem exists_radical_action :
    ∃ a : LL →* Aut U,
      (∀ l : LL, inc ≫ (innerHom L (Fin n) (unitEmbedding (algebraMap F L) l.val)).hom =
        (a l).hom ≫ inc) ∧
      (∀ (l : LL) (z : Fˣ), l.val = GeneralLinearGroup.scalar (Fin n) z →
        innerHom L (Fin n) (unitEmbedding (algebraMap F L) l.val) = 1) := by
  let act : LL →* Aut G := (innerHom L (Fin n)).comp
    ((unitEmbedding (algebraMap F L)).comp (LL).subtype)
  have hnormal : ∀ l : LL, act l ∈ normalizer inc := by
    intro l
    let q := SourceLinearRationalCentralizerR6.pullback F L d n lam hn hLang l.val
    let C := SourceLinearFixedReindexR6.reindexGL F L d n lam q
    have hC : C ∈ GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L :=
      (WeightCentralizerReindexR6.linearEquiv_mem idx w WF
        (by intro i; simp only [Function.comp_apply, Equiv.symm_apply_apply]) L q).mpr
        ((SourceLinearRationalWeightSubgroupR6.mem_rationalL F L d n lam hn hLang w l.val).mp l.property)
    have he : unitEmbedding (algebraMap F L) l.val = C0 * C * C0⁻¹ := by
      have hh := SourceLinearLangChoiceR6.fixedToStandard_embedding F L d n lam hn hLang
        ((SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).symm l.val)
      rw [MulEquiv.apply_symm_apply] at hh
      exact hh
    change innerHom L (Fin n) (unitEmbedding (algebraMap F L) l.val) ∈ normalizer inc
    rw [he]
    exact SpecialLinearStrictSchemeNormalizerR8.conjugated_inner_mem L (Fin n) WF C0 ⟨C, hC⟩
  letI : Mono inc := SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion_mono L (Fin n) WF C0
  refine ⟨SchemeAutomorphismRestrictionR8.action inc act hnormal, ?_, ?_⟩
  · intro l
    exact SchemeAutomorphismRestrictionR8.action_square inc act hnormal l
  · intro l z hl
    rw [hl, show unitEmbedding (algebraMap F L) (GeneralLinearGroup.scalar (Fin n) z) =
      GeneralLinearGroup.scalar (Fin n) (Units.map (algebraMap F L).toMonoidHom z) from
        GeneralLinearGroup.map_scalar (algebraMap F L) z]
    exact SpecialLinearInnerGraphSchemePointsR8.inner_scalar L (Fin n) _
end Linear

namespace Unitary
open FiniteUnitaryEigenKernelProfilesR3 CenteredStandardUnitaryGroupR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0 < n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (w : Index L (inverseFrobenius F L) d n lam → ℤ)
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e w
local notation "idx" => SourceUnitaryFixedReindexR6.indexEquiv F L d n lam
local notation "WF" => w ∘ (idx).symm
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)
local notation "U" => SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) WF
local notation "inc" => SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion L (Fin n) WF C0

theorem exists_radical_action :
    ∃ a : LL →* Aut U,
      (∀ l : LL, inc ≫ (innerHom L (Fin n) (unitEmbedding e.toRingHom l.val.val)).hom =
        (a l).hom ≫ inc) ∧
      (∀ (l : LL) (z : Kˣ), l.val.val = GeneralLinearGroup.scalar (Fin n) z →
        innerHom L (Fin n) (unitEmbedding e.toRingHom l.val.val) = 1) := by
  let act : LL →* Aut G := (innerHom L (Fin n)).comp
    ((unitEmbedding e.toRingHom).comp ((standardGU F K hquad n).subtype.comp (LL).subtype))
  have hnormal : ∀ l : LL, act l ∈ normalizer inc := by
    intro l
    let q := SourceUnitaryRationalSubgroupR6.backMatrix F L d n lam hn hLang K hquad e l.val
    let C := SourceUnitaryFixedReindexR6.reindexGL F L d n lam q
    have hC : C ∈ GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L :=
      (WeightCentralizerReindexR6.linearEquiv_mem idx w WF
        (by intro i; simp only [Function.comp_apply, Equiv.symm_apply_apply]) L q).mpr
        ((SourceUnitaryRationalSubgroupR6.mem_rationalL F L d n lam hn hLang K hquad e w l.val).mp l.property)
    have he : unitEmbedding e.toRingHom l.val.val = C0 * C * C0⁻¹ := by
      have hh := SourceUnitaryLangDescentR6.equiv_embedding F L d n lam hn hLang K hquad e
        ((SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e).symm l.val)
      rw [MulEquiv.apply_symm_apply] at hh
      rw [SourceUnitaryRationalSubgroupR6.inverse_matrix] at hh
      exact hh
    change innerHom L (Fin n) (unitEmbedding e.toRingHom l.val.val) ∈ normalizer inc
    rw [he]
    exact SpecialLinearStrictSchemeNormalizerR8.conjugated_inner_mem L (Fin n) WF C0 ⟨C, hC⟩
  letI : Mono inc := SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion_mono L (Fin n) WF C0
  refine ⟨SchemeAutomorphismRestrictionR8.action inc act hnormal, ?_, ?_⟩
  · intro l
    exact SchemeAutomorphismRestrictionR8.action_square inc act hnormal l
  · intro l z hl
    rw [hl, show unitEmbedding e.toRingHom (GeneralLinearGroup.scalar (Fin n) z) =
      GeneralLinearGroup.scalar (Fin n) (Units.map e.toMonoidHom z) from
        GeneralLinearGroup.map_scalar e.toRingHom z]
    exact SpecialLinearInnerGraphSchemePointsR8.inner_scalar L (Fin n) _
end Unitary
end Feit.SourceRegularLeviRadicalActionR36
