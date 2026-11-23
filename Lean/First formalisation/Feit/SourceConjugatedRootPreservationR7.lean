import Feit.ConjugatedSubgroupRootR7
import Feit.SourceConjugateActionRestrictionR7

/-! SAME-source scalar stabilization and exact semidirect conjugacy imply
that the ORIGINAL matrix root preserves the conjugated actual special
centralizer image. No subgroup preservation or rational-left-factor premise. -/
noncomputable section
open scoped Classical
namespace Feit.SourceConjugatedRootPreservationR7
open Matrix StandardUnitaryMatrixActionsR7 SemidirectFrobeniusRootR7
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6

namespace Linear
open SourceConjugateCentralizerLangR7.Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam

theorem preserves (h : GeneralLinearGroup (Fin n) L) (sigma : L≃+*L) (b : Bool)
    (y : SpecialLinearGroup (Fin n) L) (z : Lˣ)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*matrixAction L (I:=Fin n) sigma b)
      (coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ z*coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam))
    (l : image F L d n lam W h) (v : GeneralLinearGroup (Fin n) L)
    (hv : element _ v 1*element _ 1 (matrixAction L (I:=Fin n) sigma b)*(element _ v 1)⁻¹=
      element _ (l.val*SpecialLinearGroup.toGL y) (matrixAction L (I:=Fin n) sigma b))
    (g : GeneralLinearGroup (Fin n) L) :
    matrixAction L (I:=Fin n) sigma b g∈(image F L d n lam W h).comap (MulAut.conj v).toMonoidHom ↔
      g∈(image F L d n lam W h).comap (MulAut.conj v).toMonoidHom := by
  have hp : ∀g,(MulAut.conj (SpecialLinearGroup.toGL y)*matrixAction L (I:=Fin n) sigma b) g∈
      image F L d n lam W h ↔g∈image F L d n lam W h := by
    intro g
    exact ScalarLabelConjugateRestrictionR7.preserves_image L (scalarFrobenius F L) d n lam (Fin n)
      (SourceLinearFixedReindexR6.indexEquiv F L d n lam) h sigma b (SpecialLinearGroup.toGL y) z hs g
  exact ConjugatedSubgroupRootR7.root_preserves_of_semidirect
    (image F L d n lam W h) (matrixAction L (I:=Fin n) sigma b)
    (SpecialLinearGroup.toGL y) l.val v l.property hp hv g
end Linear

namespace Unitary
open SourceConjugateCentralizerLangR7.Unitary
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam

theorem preserves (h : GeneralLinearGroup (Fin n) L) (sigma : L≃+*L) (b : Bool)
    (y : SpecialLinearGroup (Fin n) L) (z : Lˣ)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*matrixAction L (I:=Fin n) sigma b)
      (coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ z*coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam))
    (l : image F L d n lam W h) (v : GeneralLinearGroup (Fin n) L)
    (hv : element _ v 1*element _ 1 (matrixAction L (I:=Fin n) sigma b)*(element _ v 1)⁻¹=
      element _ (l.val*SpecialLinearGroup.toGL y) (matrixAction L (I:=Fin n) sigma b))
    (g : GeneralLinearGroup (Fin n) L) :
    matrixAction L (I:=Fin n) sigma b g∈(image F L d n lam W h).comap (MulAut.conj v).toMonoidHom ↔
      g∈(image F L d n lam W h).comap (MulAut.conj v).toMonoidHom := by
  have hp : ∀g,(MulAut.conj (SpecialLinearGroup.toGL y)*matrixAction L (I:=Fin n) sigma b) g∈
      image F L d n lam W h ↔g∈image F L d n lam W h := by
    intro g
    exact ScalarLabelConjugateRestrictionR7.preserves_image L (inverseFrobenius F L) d n lam (Fin n)
      (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam) h sigma b (SpecialLinearGroup.toGL y) z hs g
  exact ConjugatedSubgroupRootR7.root_preserves_of_semidirect
    (image F L d n lam W h) (matrixAction L (I:=Fin n) sigma b)
    (SpecialLinearGroup.toGL y) l.val v l.property hp hv g
end Unitary

end Feit.SourceConjugatedRootPreservationR7
