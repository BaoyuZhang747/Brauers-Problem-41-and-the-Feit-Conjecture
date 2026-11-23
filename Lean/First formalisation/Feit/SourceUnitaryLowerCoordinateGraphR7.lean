import Feit.SourceUnitaryLowerCoordinatePointsR7
import Feit.SourceUnitaryLowerFGraphR7

/-! The proved all-F-algebra lower graph action, after the SAME-e/h split
coordinate equivalence, is the literal original reindexed inverse-transpose
action on the original weight centralizer. No action comparison is assumed. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLowerCoordinateGraphR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6 SourceUnitaryLowerTensorComparisonR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)

def sourceGraph (A : Type) [CommRing A] :
    MulAut (GeneralLinearWeightCentralizerR6.centralizer (Index L (inverseFrobenius F L) d n lam)
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) A) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _
    (GeneralLinearCorrectedGraphR6.corrected _ A
      (ScalarLabelGraphPermutationR6.permutation L (inverseFrobenius F L) d n lam z.val hgraph))
    (ScalarLabelAllGraphCocharacterR6.graph_preserves_centralizer L (inverseFrobenius F L) d n lam z.val hgraph A)

theorem sourceGraph_val (A : Type) [CommRing A]
    (g : GeneralLinearWeightCentralizerR6.centralizer (Index L (inverseFrobenius F L) d n lam)
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) A) :
    (sourceGraph F L d n lam z hgraph A g).val=
      GeneralLinearCorrectedGraphR6.corrected _ A
        (ScalarLabelGraphPermutationR6.permutation L (inverseFrobenius F L) d n lam z.val hgraph) g.val := rfl

variable (hn : 0<n) (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]
  (hDescent :
    letI : Algebra K L := e.toRingHom.toAlgebra
    letI : IsScalarTower F K L := IsScalarTower.of_algHom e
    letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
    letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
    AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

theorem pointEquiv_graph
    (g : lowerPoints F L d n lam hn hLang K hquad e z hgraph A) :
    SourceUnitaryLowerCoordinatePointsR7.pointEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent
      (SourceUnitaryLowerFGraphR7.graph F L d n lam hn hLang K hquad e z hgraph A hDescent g)=
    sourceGraph F L d n lam z hgraph A
      (SourceUnitaryLowerCoordinatePointsR7.pointEquiv F L d n lam hn hLang K hquad e z hgraph A hDescent g) := by
  apply Subtype.ext
  exact SourceUnitaryTensorGraphR7.graph_square F L d n lam hn hLang K hquad e z hgraph A g.val

end Feit.SourceUnitaryLowerCoordinateGraphR7
