import Feit.SourceUnitaryTensorGraphR7

/-! Literal same-weight subgroup preimages in the actual tensor GU/SU.
The SAME-h corrected graph preserves them over every commutative base algebra,
and original finite points recover exactly the already constructed rational
subgroups. No density or geometric Levi assertion is used. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryTensorSubgroupsR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6 SourceUnitaryFixedReindexR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open QuadraticUnitaryOriginalPointsR7 SourceUnitaryTensorGraphR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
  (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

local notation "J" => Index L (inverseFrobenius F L) d n lam

def subgroup : Subgroup (QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A) :=
  (GeneralLinearWeightCentralizerR6.centralizer J
    (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) A).comap
      (coordinates F L d n lam hn hLang K hquad e A).toMonoidHom

def specialSubgroup : Subgroup (QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A) :=
  (subgroup F L d n lam hn hLang K hquad e z hgraph A).comap
    (QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A).subtype

local instance specialNormal : (QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A).Normal := by
  unfold QuadraticSplitUnitaryCoordinatesR7.special RingInvolutionUnitaryTransportR7.special
  infer_instance

def specialGraphAction : MulAut (QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A) :=
  (MulAut.conjNormal (innerPoint F L d n lam hn hLang K hquad e z hgraph A))*
    QuadraticUnitaryGraphCoordinatesR7.specialAction (Fin n) F K hquad A

theorem specialGraph_toUnitary (g : QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A) :
    (specialGraphAction F L d n lam hn hLang K hquad e z hgraph A g).val=
      graphAction F L d n lam hn hLang K hquad e z hgraph A g.val := rfl

theorem graph_mem (g : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A) :
    graphAction F L d n lam hn hLang K hquad e z hgraph A g∈subgroup F L d n lam hn hLang K hquad e z hgraph A ↔
      g∈subgroup F L d n lam hn hLang K hquad e z hgraph A := by
  change coordinates F L d n lam hn hLang K hquad e A
    (graphAction F L d n lam hn hLang K hquad e z hgraph A g)∈
      GeneralLinearWeightCentralizerR6.centralizer J
        (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) A ↔
    coordinates F L d n lam hn hLang K hquad e A g∈
      GeneralLinearWeightCentralizerR6.centralizer J
        (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) A
  rw [graph_square]
  exact ScalarLabelAllGraphCocharacterR6.graph_preserves_centralizer
    L (inverseFrobenius F L) d n lam z.val hgraph A _

theorem specialGraph_mem (g : QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A) :
    specialGraphAction F L d n lam hn hLang K hquad e z hgraph A g∈specialSubgroup F L d n lam hn hLang K hquad e z hgraph A ↔
      g∈specialSubgroup F L d n lam hn hLang K hquad e z hgraph A := by
  change (specialGraphAction F L d n lam hn hLang K hquad e z hgraph A g).val∈
    subgroup F L d n lam hn hLang K hquad e z hgraph A ↔
      g.val∈subgroup F L d n lam hn hLang K hquad e z hgraph A
  rw [specialGraph_toUnitary]
  exact graph_mem F L d n lam hn hLang K hquad e z hgraph A g.val

theorem original_graph (g : standardGU F K hquad n) :
    graphAction F L d n lam hn hLang K hquad e z hgraph A (baseChangeGU F K hquad n A g)=
      baseChangeGU F K hquad n A
        (SourceUnitaryRationalGraphSubgroupR6.graphAction F L d n lam hn hLang K hquad e z hgraph g) := by
  rw [SourceUnitaryPreferredActionsR7.graph_recognition]
  change innerPoint F L d n lam hn hLang K hquad e z hgraph A*
    QuadraticUnitaryGraphCoordinatesR7.action (Fin n) F K hquad A (baseChangeGU F K hquad n A g)*
      (innerPoint F L d n lam hn hLang K hquad e z hgraph A)⁻¹=
    baseChangeGU F K hquad n A
      (SourceUnitaryPreferredActionsR7.graphInner F L d n lam hn hLang K hquad e z hgraph*
        StandardGeneralUnitaryAutomorphismsR3.graph F K hquad n g*
          (SourceUnitaryPreferredActionsR7.graphInner F L d n lam hn hLang K hquad e z hgraph)⁻¹)
  rw [map_mul,map_mul,map_inv,QuadraticUnitaryGraphCoordinatesR7.original_graph_square]
  rfl

theorem original_special_graph (g : standardSU F K hquad n) :
    specialGraphAction F L d n lam hn hLang K hquad e z hgraph A (baseChangeSU F K hquad n A g)=
      baseChangeSU F K hquad n A
        (SourceUnitaryRationalSpecialActionsR6.graphSpecial F L d n lam hn hLang K hquad e z hgraph g) := by
  apply Subtype.ext
  rw [specialGraph_toUnitary]
  have hh := original_graph F L d n lam hn hLang K hquad e z hgraph A (toGU F K hquad n g)
  rw [← SourceUnitaryRationalSpecialActionsR6.graphSpecial_toGU] at hh
  exact hh

theorem coordinates_original (g : standardGU F K hquad n) :
    coordinates F L d n lam hn hLang K hquad e L (baseChangeGU F K hquad n L g)=
      SourceUnitaryRationalSubgroupR6.backMatrix F L d n lam hn hLang K hquad e g := by
  rw [coordinates_apply,original_coordinate]
  have hh : mappedSolution F L d n lam hn hLang L=
      SourceUnitaryLangDescentR6.solution F L d n lam hn hLang := by apply Units.ext; rfl
  rw [hh]
  rfl

theorem original_mem (g : standardGU F K hquad n) :
    baseChangeGU F K hquad n L g∈subgroup F L d n lam hn hLang K hquad e z hgraph L ↔
      g∈SourceUnitaryRationalGraphSubgroupR6.subgroupL F L d n lam hn hLang K hquad e z hgraph := by
  change coordinates F L d n lam hn hLang K hquad e L (baseChangeGU F K hquad n L g)∈
    GeneralLinearWeightCentralizerR6.centralizer J
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) L ↔
    g∈SourceUnitaryRationalGraphSubgroupR6.subgroupL F L d n lam hn hLang K hquad e z hgraph
  rw [coordinates_original]
  exact (SourceUnitaryRationalSubgroupR6.mem_rationalL F L d n lam hn hLang K hquad e _ g).symm

theorem original_special_mem (g : standardSU F K hquad n) :
    baseChangeSU F K hquad n L g∈specialSubgroup F L d n lam hn hLang K hquad e z hgraph L ↔
      g∈SourceUnitaryRationalGraphSubgroupR6.subgroupM F L d n lam hn hLang K hquad e z hgraph := by
  change baseChangeGU F K hquad n L (toGU F K hquad n g)∈
    subgroup F L d n lam hn hLang K hquad e z hgraph L ↔
      g∈SourceUnitaryRationalGraphSubgroupR6.subgroupM F L d n lam hn hLang K hquad e z hgraph
  rw [original_mem,SourceUnitaryRationalGraphSubgroupR6.subgroupM_eq_comap]
  rfl

variable (B : Type) [CommRing B] [Algebra L B] [Algebra F B] [IsScalarTower F L B]
  (f : A →ₐ[L] B)

theorem specialGraph_natural (g : QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A) :
    QuadraticSplitUnitaryCoordinatesR7.specialMap (Fin n) F K hquad L A B f
      (specialGraphAction F L d n lam hn hLang K hquad e z hgraph A g)=
        specialGraphAction F L d n lam hn hLang K hquad e z hgraph B
          (QuadraticSplitUnitaryCoordinatesR7.specialMap (Fin n) F K hquad L A B f g) := by
  apply Subtype.ext
  change QuadraticSplitUnitaryCoordinatesR7.map (Fin n) F K hquad L A B f
    (specialGraphAction F L d n lam hn hLang K hquad e z hgraph A g).val=
      (specialGraphAction F L d n lam hn hLang K hquad e z hgraph B
        (QuadraticSplitUnitaryCoordinatesR7.specialMap (Fin n) F K hquad L A B f g)).val
  rw [specialGraph_toUnitary,specialGraph_toUnitary]
  exact graphAction_natural F L d n lam hn hLang K hquad e z hgraph A B f g.val

end Feit.SourceUnitaryTensorSubgroupsR7
