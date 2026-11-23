import Feit.SourceChosenLeviLinearBaseTriangleR11
import Feit.SourceLeviSkewPointNaturalityR10
import Feit.SourceLinearCentralizerLangR7
import Feit.ScalarLabelAllGraphWeightsR6

/-! The original rational-M inclusion triangle transported through a cyclic
point tuple, before introducing any mixed generator or power witness. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceChosenLeviLinearTupleTriangleR11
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

local notation "WF" => W ∘ Equiv.symm (SourceLinearFixedReindexR6.indexEquiv F L d n lam)
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "M" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) WF
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)
local notation "j" => SpecialLinearConjugateAmbientSchemeR8.inclusion L (Fin n) WF C0
local notation "e0" => SourceLeviSchemeFixedPointsR8.Linear.originalEquiv F L d n lam hn hLang p f hq W hW

theorem tuple_triangle
    (psiM : End (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) WF))
    (psiG : End (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)))
    (hpsi : j ≫ psiG = psiM ≫ j) (m : ℕ)
    (g : SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph)) :
    HomogeneousSkewLangTranslationR8.pointTuple L m M psiM (e0 g).val ≫
      (SkewEndomorphismNaturalityR8.productMap j (m+1)).hom.hom =
    HomogeneousSkewLangTranslationR8.pointTuple L m G psiG
      (StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq g.val) := by
  have hb := SourceChosenLeviLinearBaseTriangleR11.triangle
    F L d n lam hn hLang p f hq z hgraph g
  exact (SourceLeviSkewPointNaturalityR10.pointTuple_natural
    L M G j psiM psiG hpsi m (e0 g).val).trans
      (congrArg (fun v : AlgebraicSchemeActionR8.base L ⟶
          (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)).X =>
        HomogeneousSkewLangTranslationR8.pointTuple L m G psiG v) hb)

end Feit.SourceChosenLeviLinearTupleTriangleR11
