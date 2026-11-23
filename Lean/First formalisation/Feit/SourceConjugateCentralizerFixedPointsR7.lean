import Feit.SourceConjugateCentralizerLangR7
import Feit.SourceLinearRationalWeightSubgroupR6
import Feit.SourceUnitaryRationalSubgroupR6

/-! The SAME h-conjugate algebraic matrix subgroup has exactly the original
rational SL/SU subgroup at the original finite-field embedding. All weights,
Lang choices and the unitary embedding e are retained. This is a membership
comparison, not Lang surjectivity on a finite fixed group. -/

noncomputable section
open scoped Classical

namespace Feit.SourceConjugateCentralizerFixedPointsR7.Linear
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 GeneralLinearWeightCentralizerR6
open SpecialLinearWeightBlocksR6 FiniteClassicalLangStatementR6
open SourceConjugateCentralizerLangR7.Linear

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
local notation "S" => Index L (scalarFrobenius F L) d n lam

theorem coordinate_det (h : GeneralLinearGroup (Fin n) L) (g : GeneralLinearGroup S L) :
    GeneralLinearGroup.det (coordinate F L d n lam h g)=GeneralLinearGroup.det g := by
  change GeneralLinearGroup.det (h*SourceLinearFixedReindexR6.reindexGL F L d n lam g*h⁻¹)=_
  rw [map_mul,map_mul,map_inv,SourceLinearFixedReindexR6.reindexGL_det]
  simp [mul_comm,mul_assoc]

theorem image_mem_iff (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L)
    (g : GeneralLinearGroup (Fin n) L) :
    g∈image F L d n lam w h ↔
      (coordinate F L d n lam h).symm g∈centralizer S w L ∧ GeneralLinearGroup.det g=1 := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    change (coordinate F L d n lam h).symm
      (coordinate F L d n lam h (SpecialLinearGroup.toGL s))∈centralizer S w L ∧
      GeneralLinearGroup.det (coordinate F L d n lam h (SpecialLinearGroup.toGL s))=1
    rw [MulEquiv.symm_apply_apply,coordinate_det]
    exact ⟨hs,Units.ext s.property⟩
  · rintro ⟨hc,hd⟩
    let u := (coordinate F L d n lam h).symm g
    have hu : GeneralLinearGroup.det u=1 := by
      rw [← coordinate_det F L d n lam h u]
      change GeneralLinearGroup.det ((coordinate F L d n lam h)
        ((coordinate F L d n lam h).symm g))=1
      rw [MulEquiv.apply_symm_apply]
      exact hd
    let s : SpecialLinearGroup S L := ⟨u.val,congrArg Units.val hu⟩
    have hs : SpecialLinearGroup.toGL s=u := Units.ext rfl
    refine ⟨s,?_,?_⟩
    · change SpecialLinearGroup.toGL s∈centralizer S w L
      rw [hs]
      exact hc
    · change coordinate F L d n lam h (SpecialLinearGroup.toGL s)=g
      rw [hs]
      exact (coordinate F L d n lam h).apply_symm_apply g

theorem original_special_mem (w : S → ℤ) (hn : 0<n) (hLang : LinearStatement F L)
    (g : SpecialLinearGroup (Fin n) F) :
    FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL g)∈
      image F L d n lam w (SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang) ↔
    g∈SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang w := by
  rw [image_mem_iff]
  have hd : GeneralLinearGroup.det
      (FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL g))=1 := by
    apply Units.ext
    change ((g.val).map (algebraMap F L)).det=1
    exact ((algebraMap F L).map_det g.val).symm.trans
      ((congrArg (algebraMap F L) g.property).trans (map_one _))
  simp only [hd,eq_self,and_true]
  rw [SourceLinearRationalWeightSubgroupR6.mem_rationalM,
    SourceLinearRationalWeightSubgroupR6.mem_rationalL,
    SourceLinearRationalCentralizerR6.pullback_formula]
  rfl

end Feit.SourceConjugateCentralizerFixedPointsR7.Linear

namespace Feit.SourceConjugateCentralizerFixedPointsR7.Unitary
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 GeneralLinearWeightCentralizerR6
open SpecialLinearWeightBlocksR6 FiniteClassicalLangStatementR6
open SourceConjugateCentralizerLangR7.Unitary

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
local notation "S" => Index L (inverseFrobenius F L) d n lam

theorem coordinate_det (h : GeneralLinearGroup (Fin n) L) (g : GeneralLinearGroup S L) :
    GeneralLinearGroup.det (coordinate F L d n lam h g)=GeneralLinearGroup.det g := by
  change GeneralLinearGroup.det (h*SourceUnitaryFixedReindexR6.reindexGL F L d n lam g*h⁻¹)=_
  rw [map_mul,map_mul,map_inv,SourceUnitaryFixedReindexR6.reindexGL_det]
  simp [mul_comm,mul_assoc]

theorem image_mem_iff (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L)
    (g : GeneralLinearGroup (Fin n) L) :
    g∈image F L d n lam w h ↔
      (coordinate F L d n lam h).symm g∈centralizer S w L ∧ GeneralLinearGroup.det g=1 := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    change (coordinate F L d n lam h).symm
      (coordinate F L d n lam h (SpecialLinearGroup.toGL s))∈centralizer S w L ∧
      GeneralLinearGroup.det (coordinate F L d n lam h (SpecialLinearGroup.toGL s))=1
    rw [MulEquiv.symm_apply_apply,coordinate_det]
    exact ⟨hs,Units.ext s.property⟩
  · rintro ⟨hc,hd⟩
    let u := (coordinate F L d n lam h).symm g
    have hu : GeneralLinearGroup.det u=1 := by
      rw [← coordinate_det F L d n lam h u]
      change GeneralLinearGroup.det ((coordinate F L d n lam h)
        ((coordinate F L d n lam h).symm g))=1
      rw [MulEquiv.apply_symm_apply]
      exact hd
    let s : SpecialLinearGroup S L := ⟨u.val,congrArg Units.val hu⟩
    have hs : SpecialLinearGroup.toGL s=u := Units.ext rfl
    refine ⟨s,?_,?_⟩
    · change SpecialLinearGroup.toGL s∈centralizer S w L
      rw [hs]
      exact hc
    · change coordinate F L d n lam h (SpecialLinearGroup.toGL s)=g
      rw [hs]
      exact (coordinate F L d n lam h).apply_symm_apply g

theorem original_special_mem (w : S → ℤ) (hn : 0<n) (hLang : UnitaryStatement F L)
    (K : Type*) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
    (g : CenteredStandardSpecialUnitaryR3.standardSU F K hquad n) :
    FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom g.val∈
      image F L d n lam w (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang) ↔
    g∈SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e w := by
  rw [image_mem_iff]
  have hd : GeneralLinearGroup.det
      (FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom g.val)=1 := by
    apply Units.ext
    change (g.val.val.map e.toRingHom).det=1
    exact (e.toRingHom.map_det g.val.val).symm.trans
      ((congrArg e ((CenteredStandardSpecialUnitaryR3.mem_standardSU F K hquad n g.val).mp g.property).2).trans
        (map_one e))
  simp only [hd,eq_self,and_true]
  rw [SourceUnitaryRationalSubgroupR6.mem_rationalM,
    SourceUnitaryRationalSubgroupR6.mem_rationalL]
  rfl

end Feit.SourceConjugateCentralizerFixedPointsR7.Unitary
