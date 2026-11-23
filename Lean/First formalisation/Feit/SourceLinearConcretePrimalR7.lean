import Feit.SourceLinearConcreteDualR7
import Feit.SourceLinearRationalWeightSubgroupR6

/-! The concrete rational DL groups are the actual original SL and its
SAME-h lower subgroup. Reindexing, determinant, literal lower inclusion and
the original Lang coordinate are retained. No character or DL input is used. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearConcretePrimalR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearFixedReindexR6 SourceLinearFrobeniusCentralizerR6
open SourceLinearLangCoordinatesR6 SourceLinearConcreteDualR7
open SourceLinearRationalWeightSubgroupR6 ClassicalBlockRationalDLInterfaceR7
open LangFixedTransporterR3 WeightCentralizerFrobeniusPowerR6
open WeightCentralizerSemilinearR6 BlockReversalMatrixTransportR7
open GeneralLinearWeightCentralizerR6 FiniteFieldFixedMatricesR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (w : Index L (scalarFrobenius F L) d n lam → ℤ)
  (hw : ∀i j,w (frobeniusIndex F L d n lam i)=w (frobeniusIndex F L d n lam j) ↔w i=w j)
local notation "D" => datum F L d n lam hn w hw
local notation "S" => Index L (scalarFrobenius F L) d n lam

theorem reindex_corrected (g : GeneralLinearGroup S L) :
    reindexGL F L d n lam (corrected F L d n lam g)=
      matrixFrobenius F L n (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam)
        false (reindexGL F L d n lam g) := by
  rw [reindexGL_corrected]
  change permutation F L d n lam * MatrixGraphFrobeniusR3.coefficients (qFrobeniusEquiv F L)
    (reindexGL F L d n lam g) * (permutation F L d n lam)⁻¹ =
    reindex (Fin n) L (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam)
      (MatrixGraphFrobeniusR3.coefficients (qFrobeniusEquiv F L) (reindexGL F L d n lam g))
  rw [SourceStandardFrobeniusIndexR7.Linear.permutation_eq,reindex_conjugation]

theorem mem_primal_iff (g : GeneralLinearGroup S L) :
    reindexGL F L d n lam g ∈ rationalGroup F L D false ↔
      g ∈ sourceSpecial F L d n lam := by
  change (GeneralLinearGroup.det (reindexGL F L d n lam g)=1 ∧
    matrixFrobenius F L n (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam)
      false (reindexGL F L d n lam g)=reindexGL F L d n lam g) ↔
    (corrected F L d n lam g=g ∧ GeneralLinearGroup.det g=1)
  rw [reindexGL_det,←reindex_corrected F L d n lam,
    (reindexGL F L d n lam).injective.eq_iff,and_comm]

def sourceEquiv : sourceSpecial F L d n lam ≃* rationalGroup F L D false where
  toFun g := ⟨reindexGL F L d n lam g.val,(mem_primal_iff F L d n lam hn w hw g.val).mpr g.property⟩
  invFun g := ⟨(reindexGL F L d n lam).symm g.val,by
    apply (mem_primal_iff F L d n lam hn w hw _).mp
    simpa only [MulEquiv.apply_symm_apply] using g.property⟩
  left_inv g := Subtype.ext ((reindexGL F L d n lam).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((reindexGL F L d n lam).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext ((reindexGL F L d n lam).map_mul g.val k.val)

theorem sourceEquiv_val (g : sourceSpecial F L d n lam) :
    (sourceEquiv F L d n lam hn w hw g).val=reindexGL F L d n lam g.val := rfl

theorem sourceEquiv_symm_val (g : rationalGroup F L D false) :
    ((sourceEquiv F L d n lam hn w hw).symm g).val=
      (reindexGL F L d n lam).symm g.val := rfl

theorem mem_block_iff (g : GeneralLinearGroup S L) :
    reindexGL F L d n lam g ∈ centralizer (Fin n) (D).weight L ↔g∈centralizer S w L :=
  SourceParameterReindexR7.block_iff S (Fin n) L (indexEquiv F L d n lam) w g

def lowerSourceEquiv : sourceSpecialSubgroup F L d n lam w ≃* rationalGroup F L D true where
  toFun g := ⟨reindexGL F L d n lam g.val.val,
    ⟨(mem_primal_iff F L d n lam hn w hw g.val.val).mpr g.val.property,
      (mem_block_iff F L d n lam hn w hw g.val.val).mpr g.property⟩⟩
  invFun g := ⟨(sourceEquiv F L d n lam hn w hw).symm ⟨g.val,g.property.1⟩,by
    change (reindexGL F L d n lam).symm g.val ∈ centralizer S w L
    apply (mem_block_iff F L d n lam hn w hw _).mp
    rw [MulEquiv.apply_symm_apply]
    exact g.property.2⟩
  left_inv g := Subtype.ext (Subtype.ext ((reindexGL F L d n lam).symm_apply_apply g.val.val))
  right_inv g := Subtype.ext ((reindexGL F L d n lam).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext ((reindexGL F L d n lam).map_mul g.val.val k.val.val)

theorem lowerSourceEquiv_val (g : sourceSpecialSubgroup F L d n lam w) :
    (lowerSourceEquiv F L d n lam hn w hw g).val=reindexGL F L d n lam g.val.val := rfl

variable (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)

def standardEquiv : rationalGroup F L D false ≃* SpecialLinearGroup (Fin n) F :=
  (sourceEquiv F L d n lam hn w hw).symm.trans
    (SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang)

def lowerStandardEquiv : rationalGroup F L D true ≃* rationalM F L d n lam hn hLang w :=
  (lowerSourceEquiv F L d n lam hn w hw).symm.trans
    ((SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang).subgroupMap
      (sourceSpecialSubgroup F L d n lam w))

theorem standard_embedding (g : rationalGroup F L D false) :
    unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL
      (standardEquiv F L d n lam hn w hw hLang g))=
    SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang *
      (show GeneralLinearGroup (Fin n) L from g.val) *
      (SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang)⁻¹ := by
  have h := SourceLinearLangChoiceR6.specialToStandard_embedding F L d n lam hn hLang
    ((sourceEquiv F L d n lam hn w hw).symm g)
  rw [sourceEquiv_symm_val,MulEquiv.apply_symm_apply] at h
  exact h

theorem lower_inclusion (g : rationalGroup F L D true) :
    (lowerStandardEquiv F L d n lam hn w hw hLang g).val=
      standardEquiv F L d n lam hn w hw hLang ⟨g.val,g.property.1⟩ := rfl

end Feit.SourceLinearConcretePrimalR7
