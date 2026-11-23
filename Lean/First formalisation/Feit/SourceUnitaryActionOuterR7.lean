import Feit.SourceUnitaryPreferredActionsR7
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Exact outer classes of the source-corrected actions. The denominator
is the normal closure of the literal GU-conjugation image on the original
SU. Equality of that normal closure with the range and any full character
stabilizer image are separate results, not hidden in these definitions. -/
noncomputable section
namespace Feit.SourceUnitaryActionOuterR7
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

section Quotient
variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ)

def innerDiagonal : Set (MulAut (standardSU F K hquad n)) :=
  Set.range (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n)

abbrev Outer := MulAut (standardSU F K hquad n) ⧸
  Subgroup.normalClosure (innerDiagonal F K hquad n)

def projection : MulAut (standardSU F K hquad n) →* Outer F K hquad n := QuotientGroup.mk' _

theorem conjugation_projection (g : standardGU F K hquad n) :
    projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g)=1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  exact Subgroup.subset_normalClosure ⟨g,rfl⟩
end Quotient

section Source
open scoped Classical
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelWeightedSupportR6
open SourceUnitaryPreferredActionsR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type*) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (sigma : L≃+*L) (c : fixedTorus (inverseFrobenius F L) 1)

theorem field_projection
    (hfield : ∀x,weight L (inverseFrobenius F L) d n lam
      (c.val*ScalarLabelFieldCentralizerR6.unitAction L sigma x)=weight L (inverseFrobenius F L) d n lam x)
    (tau : K≃+*K) (hs : ∀x,sigma (e x)=e (tau x)) :
    projection F K hquad n
      (SourceUnitaryRationalSpecialActionsR6.fieldSpecial F L d n lam hn hLang K hquad e sigma c hfield)=
      projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau) := by
  rw [field_special_recognition F L d n lam hn hLang K hquad e sigma c hfield tau hs,
    map_mul,conjugation_projection,one_mul]

theorem inverse_projection
    (hinv : ∀x,weight L (inverseFrobenius F L) d n lam
      (c.val*ScalarLabelInverseFieldR6.inverseUnitAction L sigma x)=weight L (inverseFrobenius F L) d n lam x)
    (tau : K≃+*K) (hs : ∀x,sigma (e x)=e (tau x)) :
    projection F K hquad n
      (SourceUnitaryRationalInverseFieldR6.specialAction F L d n lam hn hLang K hquad e sigma c hinv)=
      projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n*
        StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau) := by
  rw [inverse_special_recognition F L d n lam hn hLang K hquad e sigma c hinv tau hs,
    map_mul,conjugation_projection,one_mul]

theorem graph_projection (z : fixedTorus (inverseFrobenius F L) 1)
    (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x) :
    projection F K hquad n
      (SourceUnitaryRationalSpecialActionsR6.graphSpecial F L d n lam hn hLang K hquad e z hgraph)=
      projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) := by
  rw [graph_special_recognition F L d n lam hn hLang K hquad e z hgraph,
    map_mul,conjugation_projection,one_mul]
end Source
end Feit.SourceUnitaryActionOuterR7
