import Feit.SourceLeviSchemeFixedPointsR8
import Feit.SourceLinearCentralizerLangR7
import Feit.ScalarLabelAllGraphWeightsR6

/-! The actual original rational-M inclusion triangle at the selected
weight profile. This statement has no mixed generator or cyclic-product data. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceChosenLeviLinearBaseTriangleR11
local instance overFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (p : ℕ) [Fact p.Prime] [CharP L p] (f : ℕ) (hq : Nat.card F=p^f)
  (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀ x, weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=
    weight L (scalarFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "hW" => SourceLinearCentralizerLangR7.graph_fibers F L d n lam z.val hgraph

theorem triangle (g : SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang
    (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph)) :
    (SourceLeviSchemeFixedPointsR8.Linear.originalEquiv F L d n lam hn hLang p f hq W hW g).val ≫
      (SpecialLinearConjugateAmbientSchemeR8.inclusion L (Fin n)
        (W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm)
        (SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang)).hom.hom=
      StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq g.val :=
  SourceLeviSchemeFixedPointsR8.Linear.originalEquiv_inclusion F L d n lam hn hLang p f hq W hW g

end Feit.SourceChosenLeviLinearBaseTriangleR11
