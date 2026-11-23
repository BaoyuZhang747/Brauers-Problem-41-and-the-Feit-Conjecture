import Feit.ScalarLabelAllPairMatchingR7
import Feit.ProjectiveCorrectedWordSpecialR7
import Feit.SpecialCentralizerImageLangR7
import Feit.MatrixGraphFieldScalarR7

/-! Literal scalar stabilization of the original semisimple matrix preserves
its SAME graph-chosen all-pair special centralizer. The block matching and inner factor
are derived from the actual matrix equation; no action-square or preservation
oracle is used. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelAllPairRestrictionR7
open Matrix StandardUnitaryMatrixActionsR7 MatrixPermutationConjugationR3
open FullProjectiveCentralizerR6 ScalarLabelSemilinearMatchingR7
open WeightCentralizerFrobeniusPowerR6

private theorem inner_mem_iff {G : Type*} [Group G] (C : Subgroup G) (c x : G)
    (hc : c∈C) : c*x*c⁻¹∈C ↔ x∈C := by
  constructor
  · intro hx
    have h := C.mul_mem (C.mul_mem (C.inv_mem hc) hx) hc
    have he : c⁻¹*(c*x*c⁻¹)*c=x := by group
    rwa [he] at h
  · intro hx
    exact C.mul_mem (C.mul_mem hc hx) (C.inv_mem hc)

open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelProjectiveCentralizerR6
variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (a : Lˣ)
  (hgraph : ∀x,ScalarLabelWeightedSupportR6.weight L phi d n lam (a*x⁻¹)=
    ScalarLabelWeightedSupportR6.weight L phi d n lam x)
local notation "S" => Index L phi d n lam
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L phi d n lam a hgraph

theorem centralizer_preserved (sigma : L≃+*L) (b : Bool)
    (g : GeneralLinearGroup S L) (z : Lˣ)
    (hs : g*matrixAction L (I:=S) sigma b (matrix L phi d n lam)*g⁻¹=
      GeneralLinearGroup.scalar S z*matrix L phi d n lam)
    (x : GeneralLinearGroup S L) :
    (MulAut.conj g*matrixAction L (I:=S) sigma b) x∈GeneralLinearWeightCentralizerR6.centralizer S W L ↔
      x∈GeneralLinearWeightCentralizerR6.centralizer S W L := by
  obtain ⟨e,he,hw⟩ := ScalarLabelAllPairMatchingR7.source_matching L phi d n lam a hgraph sigma b g z hs
  have hP := permutation_intertwines L S (eigenvalue L phi d n lam) sigma b z e he
  have hratio := ProjectiveCorrectedWordDefectsR7.same_word_scalar S L
    (matrixAction L (I:=S) sigma b) (matrix L phi d n lam) g (permutationUnit L e) z z hs hP
  have hc := ScalarLabelAllGraphWeightsR6.fullCentralizer_le L phi d n lam a hgraph
    (ProjectiveCorrectedWordSpecialR7.mem_of_scalar S L _ _ _ hratio)
  have ha : ambient S L e b sigma x=permutationUnit L e*matrixAction L (I:=S) sigma b x*(permutationUnit L e)⁻¹ := by
    cases b <;> exact reindex_units_eq_conjugation L e _
  have hf : (MulAut.conj g*matrixAction L (I:=S) sigma b) x=
      (g*(permutationUnit L e)⁻¹)*ambient S L e b sigma x*(g*(permutationUnit L e)⁻¹)⁻¹ := by
    rw [ha]
    change g*matrixAction L (I:=S) sigma b x*g⁻¹=_
    group
  rw [hf,inner_mem_iff _ _ _ hc]
  exact ambient_mem S L W e hw b sigma x

theorem special_image_preserved (sigma : L≃+*L) (b : Bool)
    (g : GeneralLinearGroup S L) (z : Lˣ)
    (hs : g*matrixAction L (I:=S) sigma b (matrix L phi d n lam)*g⁻¹=
      GeneralLinearGroup.scalar S z*matrix L phi d n lam)
    (x : GeneralLinearGroup S L) :
    (MulAut.conj g*matrixAction L (I:=S) sigma b) x∈SpecialCentralizerImageLangR7.image S W L ↔
      x∈SpecialCentralizerImageLangR7.image S W L := by
  rw [SpecialCentralizerImageLangR7.image_eq]
  change ((_∈GeneralLinearWeightCentralizerR6.centralizer S W L) ∧ GeneralLinearGroup.det (_)=1) ↔
    (x∈GeneralLinearWeightCentralizerR6.centralizer S W L ∧ GeneralLinearGroup.det x=1)
  rw [centralizer_preserved L phi d n lam a hgraph sigma b g z hs x,
    MatrixGraphFieldScalarR7.corrected_det S L sigma b g x]
  have hd : WeightCentralizerFixedDeterminantR7.scalarAction L b sigma (GeneralLinearGroup.det x)=1 ↔
      GeneralLinearGroup.det x=1 := by
    constructor
    · intro hx
      apply (WeightCentralizerFixedDeterminantR7.scalarAction L b sigma).injective
      exact hx.trans (map_one (WeightCentralizerFixedDeterminantR7.scalarAction L b sigma)).symm
    · intro hx
      rw [hx,map_one]
  rw [hd]

end Feit.ScalarLabelAllPairRestrictionR7
