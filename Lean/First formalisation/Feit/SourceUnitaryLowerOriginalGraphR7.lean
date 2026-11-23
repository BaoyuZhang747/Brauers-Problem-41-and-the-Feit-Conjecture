import Feit.SourceUnitaryLowerFGraphOriginalR7
import Feit.SourceUnitaryLowerOriginalPointsR7

/-! The original finite lower GU/SU graph restrictions are exactly the
F-points of the proved natural lower-unitary graph automorphisms. The
existing original subgroup equivalences and SAME Lang solution are reused. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLowerOriginalGraphR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelWeightedSupportR6
open ScalarLabelAllGraphWeightsR6 SourceUnitaryRationalGraphSubgroupR6
open SourceUnitaryRationalSpecialActionsR6 SourceUnitaryLowerOriginalPointsR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)

def graph : MulAut (subgroupL F L d n lam hn hLang K hquad e z hgraph) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _
    (graphAction F L d n lam hn hLang K hquad e z hgraph)
    (graph_mem F L d n lam hn hLang K hquad e z hgraph)

def specialGraph : MulAut (subgroupM F L d n lam hn hLang K hquad e z hgraph) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _
    (graphSpecial F L d n lam hn hLang K hquad e z hgraph)
    (graphSpecial_mem F L d n lam hn hLang K hquad e z hgraph)

theorem graph_val (g : subgroupL F L d n lam hn hLang K hquad e z hgraph) :
    (graph F L d n lam hn hLang K hquad e z hgraph g).val=
      graphAction F L d n lam hn hLang K hquad e z hgraph g.val := rfl

theorem specialGraph_val (g : subgroupM F L d n lam hn hLang K hquad e z hgraph) :
    (specialGraph F L d n lam hn hLang K hquad e z hgraph g).val=
      graphSpecial F L d n lam hn hLang K hquad e z hgraph g.val := rfl

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

theorem originalEquiv_graph (g : subgroupL F L d n lam hn hLang K hquad e z hgraph) :
    SourceUnitaryLowerFGraphR7.graph F L d n lam hn hLang K hquad e z hgraph F hDescent
      (originalEquiv F L d n lam hn hLang K hquad e
        (sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) g)=
    originalEquiv F L d n lam hn hLang K hquad e
      (sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph)
      (graph F L d n lam hn hLang K hquad e z hgraph g) := by
  apply Subtype.ext
  exact SourceUnitaryLowerFGraphOriginalR7.original_F_point F L d n lam hn hLang K hquad e z hgraph g.val

theorem originalSpecialEquiv_graph (g : subgroupM F L d n lam hn hLang K hquad e z hgraph) :
    SourceUnitaryLowerFGraphR7.specialGraph F L d n lam hn hLang K hquad e z hgraph F hDescent
      (originalSpecialEquiv F L d n lam hn hLang K hquad e
        (sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) g)=
    originalSpecialEquiv F L d n lam hn hLang K hquad e
      (sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph)
      (specialGraph F L d n lam hn hLang K hquad e z hgraph g) := by
  apply Subtype.ext
  exact SourceUnitaryLowerFGraphOriginalR7.original_special_F_point F L d n lam hn hLang K hquad e z hgraph g.val

end Feit.SourceUnitaryLowerOriginalGraphR7
