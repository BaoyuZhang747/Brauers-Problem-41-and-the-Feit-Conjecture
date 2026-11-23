import Feit.SourceLeviSchemeFixedPointsR8
import Feit.SourceUnitaryCentralizerLangR7
import Feit.ScalarLabelAllGraphWeightsR6

/-! The actual original rational-M inclusion triangle at the selected
weight profile. This statement has no mixed generator or cyclic-product data. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceChosenLeviUnitaryBaseTriangleR11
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

theorem triangle (g : SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e
    (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph)) :
    (SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv F L d n lam hn hLang p f hq W hW K hquad e g).val ≫
      (SpecialLinearConjugateAmbientSchemeR8.inclusion L (Fin n)
        (W ∘ Equiv.symm (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam))
        (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)).hom.hom=
      StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad e n p f hq g.val :=
  SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv_inclusion F L d n lam hn hLang p f hq W hW K hquad e g

end Feit.SourceChosenLeviUnitaryBaseTriangleR11
