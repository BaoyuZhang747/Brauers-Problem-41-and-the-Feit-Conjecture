import Feit.SourceUnitaryLangWordR7
import Feit.SourceUnitaryRationalInverseFieldR6
import Feit.StandardSpecialUnitaryAutomorphismsR3

/-! Actual source graph, field and combined inverse-field corrections are
inner-by-standard actions on the SAME original GU and SU. Every inner
factor is an explicit genuine GU element built from the SAME Lang h;
permutation commutation and matrix comparison are proved, not assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryPreferredActionsR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6 SourceUnitaryFrobeniusCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SourceUnitaryLangWordR7 StandardUnitaryMatrixActionsR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type*) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (sigma : L≃+*L) (c : fixedTorus (inverseFrobenius F L) 1)

section Field
variable (hfield : ∀x,weight L (inverseFrobenius F L) d n lam
  (c.val*ScalarLabelFieldCentralizerR6.unitAction L sigma x)=weight L (inverseFrobenius F L) d n lam x)

omit [IsAlgClosed L] in
theorem fieldPermutation_commute : Commute (frobeniusIndex F L d n lam)
    (ScalarLabelFieldCentralizerR6.fieldIndex L (inverseFrobenius F L) d n lam sigma c.val hfield) := by
  apply Equiv.ext
  exact SourceUnitaryFrobeniusFieldR6.index_commute F L d n lam sigma c hfield

def fieldInner : standardGU F K hquad n :=
  innerElement F L d n lam hn hLang K hquad e _
    (fieldPermutation_commute F L d n lam sigma c hfield) sigma false

theorem field_recognition (tau : K≃+*K) (hs : ∀x,sigma (e x)=e (tau x)) :
    SourceUnitaryRationalGraphSubgroupR6.fieldAction F L d n lam hn hLang K hquad e sigma c hfield=
      MulAut.conj (fieldInner F L d n lam hn hLang K hquad e sigma c hfield)*
        StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau :=
  recognition F L d n lam hn hLang K hquad e _
    (fieldPermutation_commute F L d n lam sigma c hfield) sigma false tau hs
    (SourceUnitaryFrobeniusFieldR6.fieldOnFixed F L d n lam sigma c hfield) (fun _ => rfl)

theorem field_special_recognition (tau : K≃+*K) (hs : ∀x,sigma (e x)=e (tau x)) :
    SourceUnitaryRationalSpecialActionsR6.fieldSpecial F L d n lam hn hLang K hquad e sigma c hfield=
      StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n
        (fieldInner F L d n lam hn hLang K hquad e sigma c hfield)*
        StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  have hh := SourceUnitaryRationalSpecialActionsR6.fieldSpecial_toGU F L d n lam hn hLang K hquad e sigma c hfield g
  rw [field_recognition F L d n lam hn hLang K hquad e sigma c hfield tau hs] at hh
  exact congrArg (fun u : standardGU F K hquad n => u.val) hh
end Field

section InverseField
variable (hinv : ∀x,weight L (inverseFrobenius F L) d n lam
  (c.val*ScalarLabelInverseFieldR6.inverseUnitAction L sigma x)=weight L (inverseFrobenius F L) d n lam x)

omit [IsAlgClosed L] in
theorem inversePermutation_commute : Commute (frobeniusIndex F L d n lam)
    (ScalarLabelInverseFieldR6.inverseIndex L (inverseFrobenius F L) d n lam sigma c.val hinv) := by
  apply Equiv.ext
  exact SourceUnitaryFrobeniusInverseFieldR6.index_commute F L d n lam sigma c hinv

def inverseInner : standardGU F K hquad n :=
  innerElement F L d n lam hn hLang K hquad e _
    (inversePermutation_commute F L d n lam sigma c hinv) sigma true

theorem inverse_recognition (tau : K≃+*K) (hs : ∀x,sigma (e x)=e (tau x)) :
    SourceUnitaryRationalInverseFieldR6.action F L d n lam hn hLang K hquad e sigma c hinv=
      MulAut.conj (inverseInner F L d n lam hn hLang K hquad e sigma c hinv)*
        (StandardGeneralUnitaryAutomorphismsR3.graph F K hquad n*
          StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau) := by
  apply recognition F L d n lam hn hLang K hquad e _
    (inversePermutation_commute F L d n lam sigma c hinv) sigma true tau hs
    (SourceUnitaryFrobeniusInverseFieldR6.actionOnFixed F L d n lam sigma c hinv)
  intro x
  apply Units.ext
  rfl

theorem inverse_special_recognition (tau : K≃+*K) (hs : ∀x,sigma (e x)=e (tau x)) :
    SourceUnitaryRationalInverseFieldR6.specialAction F L d n lam hn hLang K hquad e sigma c hinv=
      StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n
        (inverseInner F L d n lam hn hLang K hquad e sigma c hinv)*
        (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n*
          StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau) := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  have hh := SourceUnitaryRationalInverseFieldR6.specialAction_toGU F L d n lam hn hLang K hquad e sigma c hinv g
  rw [inverse_recognition F L d n lam hn hLang K hquad e sigma c hinv tau hs] at hh
  exact congrArg (fun u : standardGU F K hquad n => u.val) hh
end InverseField

section Graph
variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)

omit [IsAlgClosed L] in
theorem graphPermutation_commute : Commute (frobeniusIndex F L d n lam)
    (ScalarLabelGraphPermutationR6.permutation L (inverseFrobenius F L) d n lam z.val hgraph) := by
  apply Equiv.ext
  exact SourceUnitaryFrobeniusGraphR6.index_commute F L d n lam z hgraph

def graphInner : standardGU F K hquad n :=
  innerElement F L d n lam hn hLang K hquad e _
    (graphPermutation_commute F L d n lam z hgraph) (RingEquiv.refl L) true

theorem graph_recognition :
    SourceUnitaryRationalGraphSubgroupR6.graphAction F L d n lam hn hLang K hquad e z hgraph=
      MulAut.conj (graphInner F L d n lam hn hLang K hquad e z hgraph)*
        StandardGeneralUnitaryAutomorphismsR3.graph F K hquad n := by
  have hh := recognition F L d n lam hn hLang K hquad e _
    (graphPermutation_commute F L d n lam z hgraph) (RingEquiv.refl L) true (RingEquiv.refl K)
    (fun _ => rfl) (SourceUnitaryFrobeniusGraphR6.graphOnFixed F L d n lam z hgraph)
    (fun x => by apply Units.ext; rfl)
  have hid : StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n (RingEquiv.refl K)=1 := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    rfl
  simpa only [groupAction,Bool.true_eq,if_true,hid,mul_one,graphInner,
    SourceUnitaryRationalGraphSubgroupR6.graphAction,SourceUnitaryLangActionsR6.graph,
    SourceUnitaryLangDescentR6.equiv] using hh

theorem graph_special_recognition :
    SourceUnitaryRationalSpecialActionsR6.graphSpecial F L d n lam hn hLang K hquad e z hgraph=
      StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n
        (graphInner F L d n lam hn hLang K hquad e z hgraph)*
        StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  have hh := SourceUnitaryRationalSpecialActionsR6.graphSpecial_toGU F L d n lam hn hLang K hquad e z hgraph g
  rw [graph_recognition F L d n lam hn hLang K hquad e z hgraph] at hh
  exact congrArg (fun u : standardGU F K hquad n => u.val) hh
end Graph

end Feit.SourceUnitaryPreferredActionsR7
