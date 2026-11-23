import Feit.SourceUnitaryPairedGraphActionR7
import Feit.SourceUnitaryPairedFieldActionR7

/-! Literal graph and prime-field restrictions on the ORIGINAL all-pair
rationalM, with the SAME Lang solution and source embedding. The lower
actions are transported from the actual block action and proved to be
exact restrictions of the existing ambient original actions. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryPairedLowerActionsR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryConcretePrimalR7 SourceUnitaryRationalSpecialActionsR6
open SourceUnitaryRationalSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (iK : K →ₐ[F] L)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "hW" => SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "D" => SourceUnitaryConcreteDualR7.datum F L d n lam hn W hW
local notation "eM" => lowerStandardEquiv F L d n lam hn W hW hLang K hquad iK

variable (p : ℕ)
local notation "Agraph" => SourceUnitaryPairedGraphActionR7.pairedAction F L d n lam hn z hgraph p

def graphLower : MulAut (rationalM F L d n lam hn hLang K hquad iK W) :=
  ((eM).symm.trans ((Agraph).primalAction true)).trans eM

theorem graph_standard_action (x : rationalGroup F L D true) :
    eM ((Agraph).primalAction true x)=graphLower F L d n lam hn hLang K hquad iK z hgraph p (eM x) := by
  simp only [graphLower,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]

theorem graphLower_val (g : rationalM F L d n lam hn hLang K hquad iK W) :
    (graphLower F L d n lam hn hLang K hquad iK z hgraph p g).val=
      graphSpecial F L d n lam hn hLang K hquad iK z hgraph g.val := by
  obtain ⟨x,rfl⟩ := (eM).surjective g
  rw [←graph_standard_action,lower_inclusion,lower_inclusion]
  have hs : (⟨((Agraph).primalAction true x).val,((Agraph).primalAction true x).property.1⟩ :
      rationalGroup F L D false)=
      (Agraph).primalAction false ⟨x.val,x.property.1⟩ := by
    apply Subtype.ext
    exact ((Agraph).primal_square true x).trans ((Agraph).primal_square false ⟨x.val,x.property.1⟩).symm
  rw [hs]
  exact SourceUnitaryPairedGraphActionR7.standard_action F L d n lam hn z hgraph hLang K hquad iK p _

variable [Fact p.Prime] [CharP L p] (k : ℕ)
  (c : fixedTorus (inverseFrobenius F L) 1)
  (hfield : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelFieldCentralizerR6.unitAction L (iterateFrobeniusEquiv L p k) x)=
      weight L (inverseFrobenius F L) d n lam x)
local notation "Afield" => SourceUnitaryPairedFieldActionR7.pairedAction F L d n lam hn z.val hgraph p k c hfield

def fieldLower : MulAut (rationalM F L d n lam hn hLang K hquad iK W) :=
  ((eM).symm.trans ((Afield).primalAction true)).trans eM

theorem field_standard_action (x : rationalGroup F L D true) :
    eM ((Afield).primalAction true x)=fieldLower F L d n lam hn hLang K hquad iK z hgraph p k c hfield (eM x) := by
  simp only [fieldLower,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]

theorem fieldLower_val (g : rationalM F L d n lam hn hLang K hquad iK W) :
    (fieldLower F L d n lam hn hLang K hquad iK z hgraph p k c hfield g).val=
      fieldSpecial F L d n lam hn hLang K hquad iK (iterateFrobeniusEquiv L p k) c hfield g.val := by
  obtain ⟨x,rfl⟩ := (eM).surjective g
  rw [←field_standard_action,lower_inclusion,lower_inclusion]
  have hs : (⟨((Afield).primalAction true x).val,((Afield).primalAction true x).property.1⟩ :
      rationalGroup F L D false)=
      (Afield).primalAction false ⟨x.val,x.property.1⟩ := by
    apply Subtype.ext
    exact ((Afield).primal_square true x).trans ((Afield).primal_square false ⟨x.val,x.property.1⟩).symm
  rw [hs]
  exact SourceUnitaryPairedFieldActionR7.standard_action F L d n lam hn z.val hgraph p k c hfield hLang K hquad iK _

end Feit.SourceUnitaryPairedLowerActionsR7
