import Feit.FixedDiagonalDeterminantLiftR8
import Feit.SourceLinearRationalSupplementR7

/-! The determinant adjustment is an actual fixed diagonal in the ORIGINAL
source coordinates. It commutes with the SAME source point and belongs to
EVERY original weight subgroup. Its retained diagonal witness also gives
normalization after arbitrary coefficient-ring maps. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearFixedDiagonalAdjustmentR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearFrobeniusCentralizerR6 SourceLinearFixedReindexR6
open SourceLinearRationalWeightSubgroupR6 SourceLinearLangChoiceR6
open LangFixedTransporterR3 ProjectiveDiagonalCentralizerR6
open FixedDiagonalDeterminantLiftR8
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
local notation "S" => Index L (scalarFrobenius F L) d n lam
local notation "E" => frobeniusIndex F L d n lam
local notation "T" => fixedToStandard F L d n lam hn hLang

theorem exists_adjustment (g : GeneralLinearGroup (Fin n) F) :
    ∃l : GeneralLinearGroup (Fin n) F, GeneralLinearGroup.det l=GeneralLinearGroup.det g ∧
      Commute l (sourcePoint F L d n lam hn hLang) ∧
      (∀w : S→ℤ,l∈rationalL F L d n lam hn hLang w) ∧
      ∃a : S→Lˣ, ((T).symm l).val=diagonalUnit L S a := by
  letI : Nonempty S := index_nonempty L (scalarFrobenius F L) d n lam hn
  let g₀ := (T).symm g
  have hg₀ : WeightCentralizerFrobeniusPowerR6.ambient S L E false
      (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) g₀.val=g₀.val := by
    rw [←SourceLinearCentralizerLangR7.corrected_eq_ambient]
    exact g₀.property
  obtain ⟨a,ha,hd⟩ := exists_fixed_diagonal S L F E
    (Classical.choice (inferInstance : Nonempty S)) false g₀.val hg₀
  have hcf : corrected F L d n lam (diagonalUnit L S a)=diagonalUnit L S a := by
    rw [SourceLinearCentralizerLangR7.corrected_eq_ambient]
    exact ha
  let c₀ : fixedSubgroup (corrected F L d n lam) := ⟨diagonalUnit L S a,hcf⟩
  refine ⟨T c₀,?_,?_,?_,?_⟩
  · apply Units.ext
    apply (algebraMap F L).injective
    calc
      algebraMap F L (T c₀).val.det=(diagonalUnit L S a).val.det :=
        fixedToStandard_det F L d n lam hn hLang c₀
      _ = g₀.val.val.det := congrArg Units.val hd
      _ = algebraMap F L g.val.det := by
        have h := fixedToStandard_det F L d n lam hn hLang g₀
        dsimp only [g₀] at h
        rw [MulEquiv.apply_symm_apply] at h
        exact h.symm
  · have hcomm : Commute c₀ (SourceLinearFixedReindexR6.fixedSourcePoint F L d n lam) := by
      apply Subtype.ext
      exact diagonal_commute S L a (eigenvalue L (scalarFrobenius F L) d n lam)
    exact hcomm.map (T).toMonoidHom
  · intro w
    exact ⟨c₀,(WeightCentralizerFixedDeterminantR7.diagonal S w L a).property,rfl⟩
  · exact ⟨a,congrArg Subtype.val ((T).symm_apply_apply c₀)⟩

def adjustment (g : GeneralLinearGroup (Fin n) F) : GeneralLinearGroup (Fin n) F :=
  Classical.choose (exists_adjustment F L d n lam hn hLang g)

theorem adjustment_det (g : GeneralLinearGroup (Fin n) F) :
    GeneralLinearGroup.det (adjustment F L d n lam hn hLang g)=GeneralLinearGroup.det g :=
  (Classical.choose_spec (exists_adjustment F L d n lam hn hLang g)).1

theorem adjustment_commute (g : GeneralLinearGroup (Fin n) F) :
    Commute (adjustment F L d n lam hn hLang g) (sourcePoint F L d n lam hn hLang) :=
  (Classical.choose_spec (exists_adjustment F L d n lam hn hLang g)).2.1

theorem adjustment_mem (g : GeneralLinearGroup (Fin n) F) (w : S→ℤ) :
    adjustment F L d n lam hn hLang g∈rationalL F L d n lam hn hLang w :=
  (Classical.choose_spec (exists_adjustment F L d n lam hn hLang g)).2.2.1 w

theorem adjustment_diagonal (g : GeneralLinearGroup (Fin n) F) :
    ∃a : S→Lˣ, ((T).symm (adjustment F L d n lam hn hLang g)).val=diagonalUnit L S a :=
  (Classical.choose_spec (exists_adjustment F L d n lam hn hLang g)).2.2.2

theorem adjusted_det (g : GeneralLinearGroup (Fin n) F) :
    GeneralLinearGroup.det ((adjustment F L d n lam hn hLang g⁻¹)*g)=1 := by
  rw [map_mul,adjustment_det,map_inv,inv_mul_cancel]

def specialLeft (g : GeneralLinearGroup (Fin n) F) : SpecialLinearGroup (Fin n) F :=
  ⟨(adjustment F L d n lam hn hLang g⁻¹*g).val,congrArg Units.val (adjusted_det F L d n lam hn hLang g)⟩

theorem specialLeft_toGL (g : GeneralLinearGroup (Fin n) F) :
    SpecialLinearGroup.toGL (specialLeft F L d n lam hn hLang g)=adjustment F L d n lam hn hLang g⁻¹*g := Units.ext rfl

end Feit.SourceLinearFixedDiagonalAdjustmentR8
