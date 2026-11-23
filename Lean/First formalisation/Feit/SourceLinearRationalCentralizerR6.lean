import Feit.SourceLinearLangChoiceR6
import Feit.ScalarLabelOrbitSemilinearR6
import Feit.SubgroupCoordinateSquareR6

/-! Genuine rational subgroups of the ORIGINAL GL and SL, through the SAME
chosen Lang coordinates. The source subgroup is the corrected-Frobenius
fixed part of the actual equality-weight centralizer for every orbit of
the full weighted scalar stabilizer. The determinant-one image is proved
to be the literal SL preimage of the GL image. No rational properness,
determinant surjectivity or Levi classification is asserted. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearRationalCentralizerR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearFrobeniusCentralizerR6 SourceLinearFixedReindexR6
open LangFixedTransporterR3 FiniteClassicalLangStatementR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)

def weightCentralizer : Subgroup (GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :=
  GeneralLinearWeightCentralizerR6.centralizer _
    (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam) L

theorem corrected_preserves (g : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    corrected F L d n lam g ∈ weightCentralizer F L d n lam ↔ g ∈ weightCentralizer F L d n lam :=
  ScalarLabelOrbitSemilinearR6.coefficients_GL L (scalarFrobenius F L) d n lam
    (ScalarLabelFieldCentralizerR6.unitAction L (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L))
    1 (frobenius_weight F L d n lam) L (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) g

def sourceCentralizer : Subgroup (fixedSubgroup (corrected F L d n lam)) :=
  (weightCentralizer F L d n lam).comap (fixedSubgroup (corrected F L d n lam)).subtype

def sourceSpecialCentralizer : Subgroup (SourceLinearLangCoordinatesR6.sourceSpecial F L d n lam) :=
  (sourceCentralizer F L d n lam).comap (SourceLinearLangCoordinatesR6.toSourceFixed F L d n lam)

variable (hn : 0 < n) (hLang : LinearStatement F L)

def rationalGL : Subgroup (GeneralLinearGroup (Fin n) F) :=
  (sourceCentralizer F L d n lam).map (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).toMonoidHom

def rationalSL : Subgroup (SpecialLinearGroup (Fin n) F) :=
  (sourceSpecialCentralizer F L d n lam).map
    (SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang).toMonoidHom

def pullback : GeneralLinearGroup (Fin n) F →*
    GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L :=
  (fixedSubgroup (corrected F L d n lam)).subtype.comp
    (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).symm.toMonoidHom

theorem rationalGL_mem (g : GeneralLinearGroup (Fin n) F) :
    g ∈ rationalGL F L d n lam hn hLang ↔
      pullback F L d n lam hn hLang g ∈ weightCentralizer F L d n lam :=
  SubgroupCoordinateSquareR6.mem_image
    (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang)
    (sourceCentralizer F L d n lam) g

theorem rationalSL_eq_comap : rationalSL F L d n lam hn hLang =
    (rationalGL F L d n lam hn hLang).comap SpecialLinearGroup.toGL :=
  SubgroupCoordinateSquareR6.image_comap
    (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang)
    (sourceCentralizer F L d n lam)
    (SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang)
    (SourceLinearLangCoordinatesR6.toSourceFixed F L d n lam) SpecialLinearGroup.toGL
    (fun g => (SourceLinearLangChoiceR6.specialToStandard_inclusion F L d n lam hn hLang g).symm)

theorem rationalSL_mem (g : SpecialLinearGroup (Fin n) F) :
    g ∈ rationalSL F L d n lam hn hLang ↔
      SpecialLinearGroup.toGL g ∈ rationalGL F L d n lam hn hLang := by
  rw [rationalSL_eq_comap]
  rfl

def specialInclusion : rationalSL F L d n lam hn hLang →* rationalGL F L d n lam hn hLang where
  toFun g := ⟨SpecialLinearGroup.toGL g.val, (rationalSL_mem F L d n lam hn hLang g.val).mp g.property⟩
  map_one' := Subtype.ext (map_one SpecialLinearGroup.toGL)
  map_mul' g k := Subtype.ext (map_mul SpecialLinearGroup.toGL g.val k.val)

theorem specialInclusion_val (g : rationalSL F L d n lam hn hLang) :
    (specialInclusion F L d n lam hn hLang g).val = SpecialLinearGroup.toGL g.val := rfl

theorem pullback_formula (g : GeneralLinearGroup (Fin n) F) :
    pullback F L d n lam hn hLang g = (reindexGL F L d n lam).symm
      ((SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang)⁻¹ *
        FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) g *
          SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang) := by
  have hs := SourceLinearLangChoiceR6.fixedToStandard_embedding F L d n lam hn hLang
    ((SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).symm g)
  rw [MulEquiv.apply_symm_apply] at hs
  change FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) g =
    SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang *
      reindexGL F L d n lam (pullback F L d n lam hn hLang g) *
        (SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang)⁻¹ at hs
  apply (reindexGL F L d n lam).injective
  rw [MulEquiv.apply_symm_apply, hs]
  group

theorem rationalGL_matrix_membership (g : GeneralLinearGroup (Fin n) F) :
    g ∈ rationalGL F L d n lam hn hLang ↔
      ∀ i j : Index L (scalarFrobenius F L) d n lam,
        ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam i ≠
          ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam j →
        ((reindexGL F L d n lam).symm
          ((SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang)⁻¹ *
            FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) g *
              SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang)).val i j = 0 := by
  rw [rationalGL_mem, pullback_formula]
  exact GeneralLinearWeightCentralizerR6.mem_centralizer _ _ _ _

theorem rationalSL_matrix_membership (g : SpecialLinearGroup (Fin n) F) :
    g ∈ rationalSL F L d n lam hn hLang ↔
      pullback F L d n lam hn hLang (SpecialLinearGroup.toGL g) ∈ weightCentralizer F L d n lam := by
  rw [rationalSL_mem, rationalGL_mem]

theorem original_fullProjective_le :
    FullProjectiveCentralizerR6.fullCentralizer L _ (matrix L (scalarFrobenius F L) d n lam) ≤
      weightCentralizer F L d n lam :=
  ScalarLabelOrbitWeightsR6.fullCentralizer_le L (scalarFrobenius F L) d n lam

theorem original_fullProjective_image_le :
    ((FullProjectiveCentralizerR6.fullCentralizer L _ (matrix L (scalarFrobenius F L) d n lam)).comap
      (fixedSubgroup (corrected F L d n lam)).subtype).map
        (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).toMonoidHom ≤
          rationalGL F L d n lam hn hLang := by
  apply Subgroup.map_mono
  exact Subgroup.comap_mono (original_fullProjective_le F L d n lam)

end Feit.SourceLinearRationalCentralizerR6
