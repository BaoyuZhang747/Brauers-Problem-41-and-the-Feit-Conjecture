import Feit.SourceLinearRationalWeightSubgroupR6
import Feit.ScalarLabelAllGraphCocharacterR6

/-! Actual GL/SL subgroups for the SAME all-pair graph weights. Corrected
Frobenius stability and full projective centralizer containment follow from
the original point-label invariance. A moved supported graph orbit gives
finite rational properness through the actual SL representation, with no
assumed finite-point density or geometric Levi identification. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearRationalGraphSubgroupR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearFrobeniusCentralizerR6 LangFixedTransporterR3
open FiniteClassicalLangStatementR6 ScalarLabelWeightedSupportR6
open ScalarLabelAllGraphWeightsR6 SourceLinearRationalWeightSubgroupR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (hn : 0<n) (hLang : LinearStatement F L) (z : Lˣ)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z*x⁻¹)=
    weight L (scalarFrobenius F L) d n lam x)

def subgroupL : Subgroup (GeneralLinearGroup (Fin n) F) :=
  rationalL F L d n lam hn hLang (sourceWeights L (scalarFrobenius F L) d n lam z hgraph)

def subgroupM : Subgroup (SpecialLinearGroup (Fin n) F) :=
  rationalM F L d n lam hn hLang (sourceWeights L (scalarFrobenius F L) d n lam z hgraph)

theorem subgroupM_eq_comap :
    subgroupM F L d n lam hn hLang z hgraph =
      (subgroupL F L d n lam hn hLang z hgraph).comap SpecialLinearGroup.toGL :=
  rationalM_eq_comap F L d n lam hn hLang _

theorem source_frobenius_stable
    (g : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    corrected F L d n lam g∈GeneralLinearWeightCentralizerR6.centralizer _
      (sourceWeights L (scalarFrobenius F L) d n lam z hgraph) L ↔
    g∈GeneralLinearWeightCentralizerR6.centralizer _
      (sourceWeights L (scalarFrobenius F L) d n lam z hgraph) L :=
  SourceLinearFrobeniusCentralizerR6.preserves_centralizer F L d n lam z hgraph g

theorem source_fullCentralizer_le :
    (FullProjectiveCentralizerR6.fullCentralizer L _
      (matrix L (scalarFrobenius F L) d n lam)).comap
        (fixedSubgroup (corrected F L d n lam)).subtype ≤
      sourceSubgroup F L d n lam (sourceWeights L (scalarFrobenius F L) d n lam z hgraph) := by
  intro g hg
  exact ScalarLabelAllGraphWeightsR6.fullCentralizer_le L (scalarFrobenius F L) d n lam z hgraph hg

theorem fullCentralizer_image_le :
    ((FullProjectiveCentralizerR6.fullCentralizer L _
      (matrix L (scalarFrobenius F L) d n lam)).comap
        (fixedSubgroup (corrected F L d n lam)).subtype).map
          (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).toMonoidHom ≤
      subgroupL F L d n lam hn hLang z hgraph :=
  Subgroup.map_mono (source_fullCentralizer_le F L d n lam z hgraph)

theorem fullProjective_le :
    FullProjectiveCentralizerR6.fullCentralizer F (Fin n)
      (SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang) ≤
        subgroupL F L d n lam hn hLang z hgraph := by
  intro g hg
  apply (mem_rationalL F L d n lam hn hLang _ g).mpr
  apply ScalarLabelAllGraphWeightsR6.fullCentralizer_le L (scalarFrobenius F L) d n lam z hgraph
  have hp := FullProjectiveCentralizerTransportR6.map_mem
    (SourceLinearRationalCentralizerR6.pullback F L d n lam hn hLang)
    (Units.map (algebraMap F L).toMonoidHom)
    (SourceLinearRationalProjectiveR6.pullback_scalar F L d n lam hn hLang)
    (SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang) g hg
  rw [SourceLinearRationalProjectiveR6.pullback_source] at hp
  exact hp

theorem sourcePoint_mem : SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang∈
    subgroupL F L d n lam hn hLang z hgraph := by
  apply fullProjective_le F L d n lam hn hLang z hgraph
  apply (FullProjectiveCentralizerR6.mem_fullCentralizer_iff F (Fin n) _ _).mpr
  exact ⟨1,by simp only [map_one,one_mul]⟩

theorem special_fullProjective_le :
    (FullProjectiveCentralizerR6.fullCentralizer F (Fin n)
      (SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang)).comap
        SpecialLinearGroup.toGL ≤ subgroupM F L d n lam hn hLang z hgraph := by
  rw [subgroupM_eq_comap]
  exact Subgroup.comap_mono (fullProjective_le F L d n lam hn hLang z hgraph)

theorem subgroupM_proper (a : Lˣ)
    (ha : weight L (scalarFrobenius F L) d n lam a≠0)
    (hne : a⁻¹*(z*a⁻¹)∉WeightedScalarStabilizerR6.stabilizer
      (weight L (scalarFrobenius F L) d n lam)) :
    subgroupM F L d n lam hn hLang z hgraph < ⊤ := by
  obtain ⟨i,j,hij⟩ := ScalarLabelAllGraphCocharacterR6.sourceWeights_ne_pair
    L (scalarFrobenius F L) d n lam z hgraph a ha hne
  exact rationalM_proper F L d n lam hn hLang _ i j hij

theorem subgroupL_proper (a : Lˣ)
    (ha : weight L (scalarFrobenius F L) d n lam a≠0)
    (hne : a⁻¹*(z*a⁻¹)∉WeightedScalarStabilizerR6.stabilizer
      (weight L (scalarFrobenius F L) d n lam)) :
    subgroupL F L d n lam hn hLang z hgraph < ⊤ := by
  obtain ⟨i,j,hij⟩ := ScalarLabelAllGraphCocharacterR6.sourceWeights_ne_pair
    L (scalarFrobenius F L) d n lam z hgraph a ha hne
  exact rationalL_proper F L d n lam hn hLang _ i j hij

end Feit.SourceLinearRationalGraphSubgroupR6
