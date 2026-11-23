import Feit.SourceLinearRationalSupplementR7
import Feit.RegularSupplementQuotientR7
import Feit.GeneralLinearDeterminantQuotientR3

/-! The literal regular quotient L/M equals G/N through the original subgroup
inclusion. The actual matrix supplement supplies surjectivity; M is identified
with its original SL/SU image, with no quotient-identification premise. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearRegularQuotientR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 SourceLinearRationalWeightSubgroupR6
open SourceLinearRationalSupplementR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (w : Index L (scalarFrobenius F L) d n lam → ℤ)
local notation "N" => GeneralLinearDeterminantQuotientR3.specialImage F (Fin n)
local notation "H" => rationalL F L d n lam hn hLang w

def lowerInclusion : rationalM F L d n lam hn hLang w →* H where
  toFun g := ⟨SpecialLinearGroup.toGL g.val,(mem_rationalM F L d n lam hn hLang w g.val).mp g.property⟩
  map_one' := Subtype.ext (map_one SpecialLinearGroup.toGL)
  map_mul' g h := Subtype.ext (map_mul SpecialLinearGroup.toGL g.val h.val)

theorem lowerImage_eq : (lowerInclusion F L d n lam hn hLang w).range=(N).subgroupOf H := by
  ext g
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s.val,rfl⟩
  · rintro ⟨s,hs⟩
    have hm : s∈rationalM F L d n lam hn hLang w :=
      (mem_rationalM F L d n lam hn hLang w s).mpr (hs.symm ▸ g.property)
    exact ⟨⟨s,hm⟩,Subtype.ext hs⟩

instance lowerImage_normal : ((lowerInclusion F L d n lam hn hLang w).range).Normal := by
  rw [lowerImage_eq]
  infer_instance

variable (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j)

noncomputable def quotientEquiv : H ⧸ (lowerInclusion F L d n lam hn hLang w).range ≃* (GeneralLinearGroup (Fin n) F) ⧸ N :=
  (QuotientGroup.quotientMulEquivOfEq (lowerImage_eq F L d n lam hn hLang w)).trans
    (RegularSupplementQuotientR7.quotientEquiv N H (fun g => by
      obtain ⟨s,l,he⟩ := exists_special_factor F L d n lam hn hLang w hw g
      exact ⟨⟨SpecialLinearGroup.toGL s,⟨s,rfl⟩⟩,l,he⟩))

theorem quotientEquiv_mk (g : H) :
    quotientEquiv F L d n lam hn hLang w hw (QuotientGroup.mk' (lowerInclusion F L d n lam hn hLang w).range g)=
      QuotientGroup.mk' N g.val := rfl

end Feit.SourceLinearRegularQuotientR7
