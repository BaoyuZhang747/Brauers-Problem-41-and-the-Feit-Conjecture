import Feit.SourceChosenLeviUnitaryRawNaturalityR11
import Feit.SourceChosenLeviUnitaryRawBaseTupleR11
import Feit.SourceLeviSkewPointNaturalityR10
import Feit.SourceUnitaryCentralizerLangR7
import Feit.ScalarLabelAllGraphWeightsR6

/-! Body-inferred composition of the two checked actual unitary tuple
components. This proof-valued definition requires direct/full-type audit. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceChosenLeviUnitaryRawTupleTriangleR11
local instance overFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (p : ℕ) [Fact p.Prime] [CharP L p] (f : ℕ) (hq : Nat.card F=p^f)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀ x, weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=
    weight L (inverseFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "hW" => SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam z.val hgraph

local notation "WF" => W ∘ Equiv.symm (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam)
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "M" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) WF
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)
local notation "j" => SpecialLinearConjugateAmbientSchemeR8.inclusion L (Fin n) WF C0
local notation "e0" => SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv F L d n lam hn hLang p f hq W hW K hquad e

def raw_tuple_triangle
    (psiM : End (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) WF))
    (psiG : End (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)))
    (hpsi : j ≫ psiG = psiM ≫ j) (m : ℕ)
    (g : SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph)) :=
  Eq.trans
    (SourceChosenLeviUnitaryRawNaturalityR11.raw_naturality
      F L d n lam hn hLang p f hq K hquad e z hgraph psiM psiG hpsi m g)
    (SourceChosenLeviUnitaryRawBaseTupleR11.raw_base_tuple
      F L d n lam hn hLang p f hq K hquad e z hgraph psiG m g)

end Feit.SourceChosenLeviUnitaryRawTupleTriangleR11
