import Feit.ScalarLabelSemilinearMatchingR7
import Feit.SpecialCentralizerImageLangR7
import Feit.MatrixGraphFieldScalarR7

/-! Literal scalar stabilization of the original semisimple matrix preserves
its SAME full-orbit special centralizer. The block matching and inner factor
are derived from the actual matrix equation; no action-square or preservation
oracle is used. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelSemilinearRestrictionR7
open Matrix StandardUnitaryMatrixActionsR7 MatrixPermutationConjugationR3
open FullProjectiveCentralizerR6 ScalarLabelSemilinearMatchingR7
open WeightCentralizerFrobeniusPowerR6

private theorem factor_in_full (L I : Type*) [Field L] [Fintype I] [DecidableEq I]
    (s a g P : GeneralLinearGroup I L) (z : Lˣ)
    (hg : g*a*g⁻¹=GeneralLinearGroup.scalar I z*s)
    (hP : P*a*P⁻¹=GeneralLinearGroup.scalar I z*s) :
    g*P⁻¹∈fullCentralizer L I s := by
  change ProjGenLinGroup.mk (g*P⁻¹)∈Subgroup.centralizer ({ProjGenLinGroup.mk s}:Set (ProjGenLinGroup I L))
  rw [Subgroup.mem_centralizer_singleton_iff]
  have hg' : ProjGenLinGroup.mk g*ProjGenLinGroup.mk a*(ProjGenLinGroup.mk g)⁻¹=ProjGenLinGroup.mk s := by
    simpa only [map_mul,map_inv,ProjGenLinGroup.mk_scalar,one_mul] using congrArg ProjGenLinGroup.mk hg
  have hP' : ProjGenLinGroup.mk P*ProjGenLinGroup.mk a*(ProjGenLinGroup.mk P)⁻¹=ProjGenLinGroup.mk s := by
    simpa only [map_mul,map_inv,ProjGenLinGroup.mk_scalar,one_mul] using congrArg ProjGenLinGroup.mk hP
  have hs : (ProjGenLinGroup.mk P)⁻¹*ProjGenLinGroup.mk s*ProjGenLinGroup.mk P=ProjGenLinGroup.mk a := by
    rw [←hP']; group
  have hh : ProjGenLinGroup.mk (g*P⁻¹)*ProjGenLinGroup.mk s*(ProjGenLinGroup.mk (g*P⁻¹))⁻¹=ProjGenLinGroup.mk s := by
    simp only [map_mul,map_inv]
    calc
      _=ProjGenLinGroup.mk g*((ProjGenLinGroup.mk P)⁻¹*ProjGenLinGroup.mk s*ProjGenLinGroup.mk P)*(ProjGenLinGroup.mk g)⁻¹ := by group
      _=ProjGenLinGroup.mk s := by rw [hs]; exact hg'
  simpa only [eq_comm] using (mul_inv_eq_iff_eq_mul.mp hh)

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
variable (lam : ScalarLabels L phi d n)
local notation "S" => Index L phi d n lam
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L phi d n lam

theorem centralizer_preserved (sigma : L≃+*L) (b : Bool)
    (g : GeneralLinearGroup S L) (z : Lˣ)
    (hs : g*matrixAction L (I:=S) sigma b (matrix L phi d n lam)*g⁻¹=
      GeneralLinearGroup.scalar S z*matrix L phi d n lam)
    (x : GeneralLinearGroup S L) :
    (MulAut.conj g*matrixAction L (I:=S) sigma b) x∈GeneralLinearWeightCentralizerR6.centralizer S W L ↔
      x∈GeneralLinearWeightCentralizerR6.centralizer S W L := by
  obtain ⟨e,he,hw⟩ := source_matching L phi d n lam sigma b g z hs
  have hP := permutation_intertwines L S (eigenvalue L phi d n lam) sigma b z e he
  have hc := ScalarLabelOrbitWeightsR6.fullCentralizer_le L phi d n lam
    (factor_in_full L S (matrix L phi d n lam) _ g (permutationUnit L e) z hs hP)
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
  rw [centralizer_preserved L phi d n lam sigma b g z hs x,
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

end Feit.ScalarLabelSemilinearRestrictionR7
