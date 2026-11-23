import Feit.ScalarLabelAllPairConjugateRestrictionR7
import Feit.SourceConjugateCentralizerLangR7

/-! The original corrected GL/GU action restricts to the SAME h-image of the
original graph-chosen all-pair special centralizer. Its actual scalar source equation
constructs tau and proves the exact inclusion square. Neither is supplied. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceAllPairActionRestrictionR7
open Matrix StandardUnitaryMatrixActionsR7
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6

private theorem conj_product {G : Type*} [Group G] (y t : G) (A : MulAut G) :
    MulAut.conj y*(MulAut.conj t*A)=MulAut.conj (y*t)*A := by
  apply MulEquiv.ext
  intro x
  change y*(t*A x*t⁻¹)*y⁻¹=(y*t)*A x*(y*t)⁻¹
  group

namespace Linear
open SourceConjugateCentralizerLangR7.Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (v : Lˣ)
  (hgraph : ∀x,ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) d n lam (v*x⁻¹)=
    ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam v hgraph

theorem exists_restriction (h : GeneralLinearGroup (Fin n) L)
    (sigma : L≃+*L) (b : Bool) (t : GeneralLinearGroup (Fin n) L)
    (y : SpecialLinearGroup (Fin n) L) (z : Lˣ)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*(MulAut.conj t*matrixAction L (I:=Fin n) sigma b))
      (coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ z*coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam)) :
    ∃ tau : MulAut (image F L d n lam W h),∀ a : image F L d n lam W h,
      (tau a).val=(MulAut.conj (SpecialLinearGroup.toGL y)*(MulAut.conj t*matrixAction L (I:=Fin n) sigma b)) a.val := by
  rw [conj_product] at hs ⊢
  exact ⟨ScalarLabelAllPairConjugateRestrictionR7.restriction L (scalarFrobenius F L) d n lam v hgraph (Fin n)
    (SourceLinearFixedReindexR6.indexEquiv F L d n lam) h sigma b (SpecialLinearGroup.toGL y*t) z hs,
    fun a => rfl⟩

end Linear

namespace Unitary
open SourceConjugateCentralizerLangR7.Unitary
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (v : Lˣ)
  (hgraph : ∀x,ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) d n lam (v*x⁻¹)=
    ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam v hgraph

theorem exists_restriction (h : GeneralLinearGroup (Fin n) L)
    (sigma : L≃+*L) (b : Bool) (t : GeneralLinearGroup (Fin n) L)
    (y : SpecialLinearGroup (Fin n) L) (z : Lˣ)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*(MulAut.conj t*matrixAction L (I:=Fin n) sigma b))
      (coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ z*coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam)) :
    ∃ tau : MulAut (image F L d n lam W h),∀ a : image F L d n lam W h,
      (tau a).val=(MulAut.conj (SpecialLinearGroup.toGL y)*(MulAut.conj t*matrixAction L (I:=Fin n) sigma b)) a.val := by
  rw [conj_product] at hs ⊢
  exact ⟨ScalarLabelAllPairConjugateRestrictionR7.restriction L (inverseFrobenius F L) d n lam v hgraph (Fin n)
    (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam) h sigma b (SpecialLinearGroup.toGL y*t) z hs,
    fun a => rfl⟩

end Unitary

end Feit.SourceAllPairActionRestrictionR7
