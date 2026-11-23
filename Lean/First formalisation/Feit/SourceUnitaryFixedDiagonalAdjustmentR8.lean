import Feit.FixedDiagonalDeterminantLiftR8
import Feit.SourceUnitaryRationalSupplementR7

/-! The determinant adjustment is an actual fixed diagonal in the ORIGINAL
source coordinates. It commutes with the SAME source point and belongs to
EVERY original weight subgroup. Its retained diagonal witness also gives
normalization after arbitrary coefficient-ring maps. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryFixedDiagonalAdjustmentR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFrobeniusCentralizerR6 SourceUnitaryFixedReindexR6
open SourceUnitaryRationalSubgroupR6 SourceUnitaryLangDescentR6
open LangFixedTransporterR3 ProjectiveDiagonalCentralizerR6
open FixedDiagonalDeterminantLiftR8
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (iK : K →ₐ[F] L)
local notation "S" => Index L (inverseFrobenius F L) d n lam
local notation "E" => frobeniusIndex F L d n lam
local notation "T" => equiv F L d n lam hn hLang K hquad iK

theorem exists_adjustment (g : standardGU F K hquad n) :
    ∃l : standardGU F K hquad n, GeneralLinearGroup.det l.val=GeneralLinearGroup.det g.val ∧
      Commute l (sourcePoint F L d n lam hn hLang K hquad iK) ∧
      (∀w : S→ℤ,l∈rationalL F L d n lam hn hLang K hquad iK w) ∧
      ∃a : S→Lˣ, ((T).symm l).val=diagonalUnit L S a := by
  letI : Nonempty S := index_nonempty L (inverseFrobenius F L) d n lam hn
  let g₀ := (T).symm g
  have hg₀ : WeightCentralizerFrobeniusPowerR6.ambient S L E true
      (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) g₀.val=g₀.val := by
    rw [←SourceUnitaryCentralizerLangR7.corrected_eq_ambient]
    exact g₀.property
  obtain ⟨a,ha,hd⟩ := exists_fixed_diagonal S L F E
    (Classical.choice (inferInstance : Nonempty S)) true g₀.val hg₀
  have hcf : corrected F L d n lam (diagonalUnit L S a)=diagonalUnit L S a := by
    rw [SourceUnitaryCentralizerLangR7.corrected_eq_ambient]
    exact ha
  let c₀ : fixedSubgroup (corrected F L d n lam) := ⟨diagonalUnit L S a,hcf⟩
  refine ⟨T c₀,?_,?_,?_,?_⟩
  · apply Units.ext
    apply iK.injective
    calc
      iK (T c₀).val.val.det=(diagonalUnit L S a).val.det :=
        SourceUnitaryLangCoordinatesR6.fixedToStandard_det F L d n lam K hquad iK
          (solution F L d n lam hn hLang) (solution_equation F L d n lam hn hLang) c₀
      _ = g₀.val.val.det := congrArg Units.val hd
      _ = iK g.val.val.det := by
        have h := SourceUnitaryLangCoordinatesR6.fixedToStandard_det F L d n lam K hquad iK
          (solution F L d n lam hn hLang) (solution_equation F L d n lam hn hLang) g₀
        change iK (T ((T).symm g)).val.val.det=g₀.val.val.det at h
        rw [MulEquiv.apply_symm_apply] at h
        exact h.symm
  · have hcomm : Commute c₀ (SourceUnitaryFixedSourcePointR6.sourcePoint F L d n lam) := by
      apply Subtype.ext
      exact diagonal_commute S L a (eigenvalue L (inverseFrobenius F L) d n lam)
    exact hcomm.map (T).toMonoidHom
  · intro w
    exact ⟨c₀,(WeightCentralizerFixedDeterminantR7.diagonal S w L a).property,rfl⟩
  · exact ⟨a,congrArg Subtype.val ((T).symm_apply_apply c₀)⟩

def adjustment (g : standardGU F K hquad n) : standardGU F K hquad n :=
  Classical.choose (exists_adjustment F L d n lam hn hLang K hquad iK g)

theorem adjustment_det (g : standardGU F K hquad n) :
    GeneralLinearGroup.det (adjustment F L d n lam hn hLang K hquad iK g).val=GeneralLinearGroup.det g.val :=
  (Classical.choose_spec (exists_adjustment F L d n lam hn hLang K hquad iK g)).1

theorem adjustment_commute (g : standardGU F K hquad n) :
    Commute (adjustment F L d n lam hn hLang K hquad iK g) (sourcePoint F L d n lam hn hLang K hquad iK) :=
  (Classical.choose_spec (exists_adjustment F L d n lam hn hLang K hquad iK g)).2.1

theorem adjustment_mem (g : standardGU F K hquad n) (w : S→ℤ) :
    adjustment F L d n lam hn hLang K hquad iK g∈rationalL F L d n lam hn hLang K hquad iK w :=
  (Classical.choose_spec (exists_adjustment F L d n lam hn hLang K hquad iK g)).2.2.1 w

theorem adjustment_diagonal (g : standardGU F K hquad n) :
    ∃a : S→Lˣ, ((T).symm (adjustment F L d n lam hn hLang K hquad iK g)).val=diagonalUnit L S a :=
  (Classical.choose_spec (exists_adjustment F L d n lam hn hLang K hquad iK g)).2.2.2

theorem adjusted_det (g : standardGU F K hquad n) :
    GeneralLinearGroup.det ((adjustment F L d n lam hn hLang K hquad iK g⁻¹).val*g.val)=1 := by
  rw [map_mul,adjustment_det]
  change GeneralLinearGroup.det (g.val⁻¹)*GeneralLinearGroup.det g.val=1
  rw [map_inv,inv_mul_cancel]

def specialLeft (g : standardGU F K hquad n) : standardSU F K hquad n :=
  let v := adjustment F L d n lam hn hLang K hquad iK g⁻¹*g
  ⟨v.val,(mem_standardSU F K hquad n v.val).mpr
    ⟨v.property,congrArg Units.val (adjusted_det F L d n lam hn hLang K hquad iK g)⟩⟩

theorem specialLeft_toGU (g : standardGU F K hquad n) :
    toGU F K hquad n (specialLeft F L d n lam hn hLang K hquad iK g)=adjustment F L d n lam hn hLang K hquad iK g⁻¹*g := rfl

end Feit.SourceUnitaryFixedDiagonalAdjustmentR8
