import Feit.SourceUnitaryRationalSupplementR7
import Feit.RegularSupplementQuotientR7
import Feit.StandardUnitaryDeterminantQuotientR3

/-! The literal regular quotient L/M equals G/N through the original subgroup
inclusion. The actual matrix supplement supplies surjectivity; M is identified
with its original SL/SU image, with no quotient-identification premise. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryRegularQuotientR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 SourceUnitaryRationalSubgroupR6
open SourceUnitaryRationalSupplementR7
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (iK : K →ₐ[F] L)
  (w : Index L (inverseFrobenius F L) d n lam → ℤ)
local notation "N" => StandardUnitaryDeterminantQuotientR3.specialImage F K hquad n
local notation "H" => rationalL F L d n lam hn hLang K hquad iK w

def lowerInclusion : rationalM F L d n lam hn hLang K hquad iK w →* H where
  toFun g := ⟨(toGU F K hquad n) g.val,(mem_rationalM F L d n lam hn hLang K hquad iK w g.val).mp g.property⟩
  map_one' := Subtype.ext (map_one (toGU F K hquad n))
  map_mul' g h := Subtype.ext (map_mul (toGU F K hquad n) g.val h.val)

theorem lowerImage_eq : (lowerInclusion F L d n lam hn hLang K hquad iK w).range=(N).subgroupOf H := by
  ext g
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s.val,rfl⟩
  · rintro ⟨s,hs⟩
    have hm : s∈rationalM F L d n lam hn hLang K hquad iK w :=
      (mem_rationalM F L d n lam hn hLang K hquad iK w s).mpr (hs.symm ▸ g.property)
    exact ⟨⟨s,hm⟩,Subtype.ext hs⟩

instance lowerImage_normal : ((lowerInclusion F L d n lam hn hLang K hquad iK w).range).Normal := by
  rw [lowerImage_eq]
  infer_instance

variable (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j)

noncomputable def quotientEquiv : H ⧸ (lowerInclusion F L d n lam hn hLang K hquad iK w).range ≃* (standardGU F K hquad n) ⧸ N :=
  (QuotientGroup.quotientMulEquivOfEq (lowerImage_eq F L d n lam hn hLang K hquad iK w)).trans
    (RegularSupplementQuotientR7.quotientEquiv N H (fun g => by
      obtain ⟨s,l,he⟩ := exists_special_factor F L d n lam hn hLang K hquad iK w hw g
      exact ⟨⟨(toGU F K hquad n) s,⟨s,rfl⟩⟩,l,he⟩))

theorem quotientEquiv_mk (g : H) :
    quotientEquiv F L d n lam hn hLang K hquad iK w hw (QuotientGroup.mk' (lowerInclusion F L d n lam hn hLang K hquad iK w).range g)=
      QuotientGroup.mk' N g.val := rfl

end Feit.SourceUnitaryRegularQuotientR7
