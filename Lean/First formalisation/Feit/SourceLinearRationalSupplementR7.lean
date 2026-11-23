import Feit.WeightCentralizerRegularSupplementR7
import Feit.SourceLinearConcretePrimalR7
import Feit.SourceLinearRationalProjectiveR6
import Feit.ProjectiveBlockFixedQuotientR7

/-! The original regular GL subgroup contains every scalar and supplements
SL. The determinant-matching lift is fixed under the actual source Frobenius
and is transported through the SAME Lang solution. Arbitrary invariant weight
fibers include both the all-orbit and all-pair source choices. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearRationalSupplementR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearFrobeniusCentralizerR6 SourceLinearFixedReindexR6
open SourceLinearRationalWeightSubgroupR6 SourceLinearLangChoiceR6
open SourceLinearConcretePrimalR7 GeneralLinearWeightCentralizerR6
open LangFixedTransporterR3 WeightCentralizerRegularSupplementR7
open ClassicalBlockRationalDLInterfaceR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (w : Index L (scalarFrobenius F L) d n lam → ℤ)
local notation "S" => Index L (scalarFrobenius F L) d n lam
local notation "E" => frobeniusIndex F L d n lam
local notation "T" => fixedToStandard F L d n lam hn hLang

theorem scalar_mem (c : Fˣ) : GeneralLinearGroup.scalar (Fin n) c∈rationalL F L d n lam hn hLang w := by
  rw [mem_rationalL,SourceLinearRationalProjectiveR6.pullback_scalar]
  exact ProjectiveBlockFixedQuotientR7.scalar_mem S L w _

theorem scalars_le : (GeneralLinearGroup.scalar (Fin n) : Fˣ →* GeneralLinearGroup (Fin n) F).range ≤
    rationalL F L d n lam hn hLang w := by
  rintro g ⟨c,rfl⟩
  exact scalar_mem F L d n lam hn hLang w c

theorem special_intersection :
    (rationalM F L d n lam hn hLang w).map SpecialLinearGroup.toGL=
      rationalL F L d n lam hn hLang w ⊓ SpecialLinearGroup.toGL.range := by
  ext g
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨(mem_rationalM F L d n lam hn hLang w s).mp hs,⟨s,rfl⟩⟩
  · rintro ⟨hg,s,rfl⟩
    exact ⟨s,(mem_rationalM F L d n lam hn hLang w s).mpr hg,rfl⟩

def toBlock : rationalL F L d n lam hn hLang w →* GeneralLinearGroup (Fin n) L :=
  (reindexGL F L d n lam).toMonoidHom.comp
    ((fixedSubgroup (corrected F L d n lam)).subtype.comp
      ((T).symm.toMonoidHom.comp (rationalL F L d n lam hn hLang w).subtype))

theorem toBlock_apply (g : rationalL F L d n lam hn hLang w) :
    toBlock F L d n lam hn hLang w g=reindexGL F L d n lam ((T).symm g.val).val := rfl

theorem toBlock_embedding (g : rationalL F L d n lam hn hLang w) :
    FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) g.val=
      conjugator F L d n lam hn hLang * toBlock F L d n lam hn hLang w g *
        (conjugator F L d n lam hn hLang)⁻¹ := by
  have h := fixedToStandard_embedding F L d n lam hn hLang ((T).symm g.val)
  rw [MulEquiv.apply_symm_apply] at h
  exact h

theorem toBlock_fixed (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j) (g : rationalL F L d n lam hn hLang w) :
    matrixFrobenius F L n (SourceLinearConcreteDualR7.datum F L d n lam hn w hw).permutation (SourceLinearConcreteDualR7.datum F L d n lam hn w hw).graph (toBlock F L d n lam hn hLang w g)=toBlock F L d n lam hn hLang w g := by
  exact (reindex_corrected F L d n lam ((T).symm g.val).val).symm.trans
    (congrArg (reindexGL F L d n lam) ((T).symm g.val).property)

theorem toBlock_mem (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j) (g : rationalL F L d n lam hn hLang w) :
    toBlock F L d n lam hn hLang w g∈centralizer (Fin n) (SourceLinearConcreteDualR7.datum F L d n lam hn w hw).weight L := by
  apply (mem_block_iff F L d n lam hn w hw _).mpr
  change ((T).symm g.val).val ∈ centralizer S w L
  exact (mem_rationalL F L d n lam hn hLang w g.val).mp g.property

theorem exists_matching_det (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j) (g : GeneralLinearGroup (Fin n) F) :
    ∃l : rationalL F L d n lam hn hLang w,GeneralLinearGroup.det l.val=GeneralLinearGroup.det g := by
  letI : Nonempty S := index_nonempty L (scalarFrobenius F L) d n lam hn
  let g₀ := (T).symm g
  have hg₀ : WeightCentralizerFrobeniusPowerR6.ambient S L E false
      (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) g₀.val=g₀.val := by
    rw [←SourceLinearCentralizerLangR7.corrected_eq_ambient]
    exact g₀.property
  obtain ⟨c,hc,hd⟩ := fixed_matching_det S L F w E hw
    (Classical.choice (inferInstance : Nonempty S)) false g₀.val hg₀
  have hcf : corrected F L d n lam c.val=c.val := by
    rw [SourceLinearCentralizerLangR7.corrected_eq_ambient]
    exact hc
  let c₀ : fixedSubgroup (corrected F L d n lam) := ⟨c.val,hcf⟩
  refine ⟨⟨T c₀,⟨c₀,c.property,rfl⟩⟩,?_⟩
  apply Units.ext
  apply (algebraMap F L).injective
  calc
    algebraMap F L (T c₀).val.det=c.val.val.det := fixedToStandard_det F L d n lam hn hLang c₀
    _ = g₀.val.val.det := congrArg Units.val hd
    _ = algebraMap F L g.val.det := by
      have h := fixedToStandard_det F L d n lam hn hLang g₀
      dsimp only [g₀] at h
      rw [MulEquiv.apply_symm_apply] at h
      exact h.symm

theorem exists_special_factor (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j) (g : GeneralLinearGroup (Fin n) F) :
    ∃s : SpecialLinearGroup (Fin n) F,∃l : rationalL F L d n lam hn hLang w,
      g=SpecialLinearGroup.toGL s*l.val := by
  obtain ⟨l,hl⟩ := exists_matching_det F L d n lam hn hLang w hw g
  have hd : GeneralLinearGroup.det (g*l.val⁻¹)=1 := by
    rw [map_mul,map_inv,hl,mul_inv_cancel]
  let s : SpecialLinearGroup (Fin n) F := ⟨(g*l.val⁻¹).val,congrArg Units.val hd⟩
  have hs : SpecialLinearGroup.toGL s=g*l.val⁻¹ := Units.ext rfl
  refine ⟨s,l,?_⟩
  rw [hs,inv_mul_cancel_right]

theorem special_sup (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j) : SpecialLinearGroup.toGL.range ⊔ rationalL F L d n lam hn hLang w=⊤ := by
  apply top_unique
  intro g _
  obtain ⟨s,l,rfl⟩ := exists_special_factor F L d n lam hn hLang w hw g
  exact Subgroup.mul_mem _
    ((show SpecialLinearGroup.toGL.range ≤ SpecialLinearGroup.toGL.range ⊔ rationalL F L d n lam hn hLang w from le_sup_left) ⟨s,rfl⟩)
    ((show rationalL F L d n lam hn hLang w ≤ SpecialLinearGroup.toGL.range ⊔ rationalL F L d n lam hn hLang w from le_sup_right) l.property)

end Feit.SourceLinearRationalSupplementR7
