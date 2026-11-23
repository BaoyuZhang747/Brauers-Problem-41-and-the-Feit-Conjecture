import Feit.SourceUnitaryRationalInverseFieldR6

/-! Whole words in the actual source-corrected field and inverse-field
representatives preserve the SAME rational L and M. This is a subgroup
of paired actual GU/SU automorphisms, with the literal inclusion square;
it is not identified with an arbitrary preferred outer section. -/
noncomputable section
open scoped Classical
namespace Feit.SourceUnitaryCorrectedWordsR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3 SourceUnitaryRationalOrbitSubgroupR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type*) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)

abbrev Pair := MulAut (standardGU F K hquad n) × MulAut (standardSU F K hquad n)

def generators : Set (Pair F n K hquad) := {a |
  (∃ sigma : L≃+*L, ∃ c : fixedTorus (inverseFrobenius F L) 1,
    ∃ hfield : ∀x,weight L (inverseFrobenius F L) d n lam
      (c.val*ScalarLabelFieldCentralizerR6.unitAction L sigma x)=weight L (inverseFrobenius F L) d n lam x,
    a=(SourceUnitaryRationalGraphSubgroupR6.fieldAction F L d n lam hn hLang K hquad e sigma c hfield,
      SourceUnitaryRationalSpecialActionsR6.fieldSpecial F L d n lam hn hLang K hquad e sigma c hfield)) ∨
  (∃ sigma : L≃+*L, ∃ c : fixedTorus (inverseFrobenius F L) 1,
    ∃ hinv : ∀x,weight L (inverseFrobenius F L) d n lam
      (c.val*ScalarLabelInverseFieldR6.inverseUnitAction L sigma x)=weight L (inverseFrobenius F L) d n lam x,
    a=(SourceUnitaryRationalInverseFieldR6.action F L d n lam hn hLang K hquad e sigma c hinv,
      SourceUnitaryRationalInverseFieldR6.specialAction F L d n lam hn hLang K hquad e sigma c hinv))}

def words : Subgroup (Pair F n K hquad) :=
  Subgroup.closure (generators F L d n lam hn hLang K hquad e)

def preserving : Subgroup (Pair F n K hquad) where
  carrier := {a | (∀g,a.1 g∈subgroupL F L d n lam hn hLang K hquad e ↔
      g∈subgroupL F L d n lam hn hLang K hquad e) ∧
    (∀g,a.2 g∈subgroupM F L d n lam hn hLang K hquad e ↔
      g∈subgroupM F L d n lam hn hLang K hquad e) ∧
    ∀g,toGU F K hquad n (a.2 g)=a.1 (toGU F K hquad n g)}
  one_mem' := ⟨fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ => rfl⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun g => (ha.1 (b.1 g)).trans (hb.1 g),
      fun g => (ha.2.1 (b.2 g)).trans (hb.2.1 g),?_⟩
    intro g
    change toGU F K hquad n (a.2 (b.2 g))=a.1 (b.1 (toGU F K hquad n g))
    rw [ha.2.2,hb.2.2]
  inv_mem' := by
    intro a ha
    refine ⟨?_,?_,?_⟩
    · intro g
      exact (ha.1 (a.1.symm g)).symm.trans (by rw [MulEquiv.apply_symm_apply])
    · intro g
      exact (ha.2.1 (a.2.symm g)).symm.trans (by rw [MulEquiv.apply_symm_apply])
    · intro g
      change toGU F K hquad n (a.2.symm g)=a.1.symm (toGU F K hquad n g)
      apply a.1.injective
      rw [MulEquiv.apply_symm_apply,←ha.2.2,MulEquiv.apply_symm_apply]

theorem words_le_preserving : words F L d n lam hn hLang K hquad e ≤
    preserving F L d n lam hn hLang K hquad e := by
  apply (Subgroup.closure_le _).mpr
  intro a ha
  rcases ha with ⟨sigma,c,hfield,rfl⟩|⟨sigma,c,hinv,rfl⟩
  · exact ⟨SourceUnitaryRationalInverseFieldR6.field_mem F L d n lam hn hLang K hquad e sigma c hfield,
      SourceUnitaryRationalInverseFieldR6.fieldSpecial_mem F L d n lam hn hLang K hquad e sigma c hfield,
      SourceUnitaryRationalSpecialActionsR6.fieldSpecial_toGU F L d n lam hn hLang K hquad e sigma c hfield⟩
  · exact ⟨SourceUnitaryRationalInverseFieldR6.action_mem F L d n lam hn hLang K hquad e sigma c hinv,
      SourceUnitaryRationalInverseFieldR6.specialAction_mem F L d n lam hn hLang K hquad e sigma c hinv,
      SourceUnitaryRationalInverseFieldR6.specialAction_toGU F L d n lam hn hLang K hquad e sigma c hinv⟩

theorem word_mem_L (a : words F L d n lam hn hLang K hquad e) (g : standardGU F K hquad n) :
    a.val.1 g∈subgroupL F L d n lam hn hLang K hquad e ↔
      g∈subgroupL F L d n lam hn hLang K hquad e :=
  (words_le_preserving F L d n lam hn hLang K hquad e a.property).1 g

theorem word_mem_M (a : words F L d n lam hn hLang K hquad e) (g : standardSU F K hquad n) :
    a.val.2 g∈subgroupM F L d n lam hn hLang K hquad e ↔
      g∈subgroupM F L d n lam hn hLang K hquad e :=
  (words_le_preserving F L d n lam hn hLang K hquad e a.property).2.1 g

theorem word_toGU (a : words F L d n lam hn hLang K hquad e) (g : standardSU F K hquad n) :
    toGU F K hquad n (a.val.2 g)=a.val.1 (toGU F K hquad n g) :=
  (words_le_preserving F L d n lam hn hLang K hquad e a.property).2.2 g

end Feit.SourceUnitaryCorrectedWordsR7
