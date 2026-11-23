import Feit.DiagonalSourceSpecialCorrectionR7
import Feit.SourceConjugateNormDefectR7

/-! SAME original source and SAME h: a literal diagonal centralizer correction
turns a GL inner representative into SL over L without changing its exact
scalar source-point law. No rationality of this new inner factor is claimed. -/
noncomputable section
open scoped Classical
namespace Feit.SourceConjugateSpecialCorrectionR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6

namespace Linear
open SourceConjugateCentralizerLangR7.Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)

theorem special_correction (hn : 0<n) (h : GeneralLinearGroup (Fin n) L)
    (f : MulAut (GeneralLinearGroup (Fin n) L)) (t : GeneralLinearGroup (Fin n) L) (z : Lˣ)
    (hs : (MulAut.conj t*f) (coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam))=
      GeneralLinearGroup.scalar _ z*coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam)) :
    ∃ (i₀ : Index L (scalarFrobenius F L) d n lam) (y : SpecialLinearGroup (Fin n) L),
      SpecialLinearGroup.toGL y=coordinate F L d n lam h
        (GeneralLinearCentralizerDeterminantR6.diagonalUnit _ L i₀ (GeneralLinearGroup.det t)⁻¹)*t ∧
      (MulAut.conj (SpecialLinearGroup.toGL y)*f) (coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ z*coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam) := by
  let i₀ := Classical.choice (index_nonempty L (scalarFrobenius F L) d n lam hn)
  obtain ⟨y,hy,hpoint⟩ := DiagonalSourceSpecialCorrectionR7.special_correction _ (Fin n) L
    (eigenvalue L (scalarFrobenius F L) d n lam) i₀ (coordinate F L d n lam h)
    (SourceConjugateNormDefectR7.Linear.coordinate_det F L d n lam h) f t z hs
  exact ⟨i₀,y,hy,hpoint⟩
end Linear

namespace Unitary
open SourceConjugateCentralizerLangR7.Unitary
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)

theorem special_correction (hn : 0<n) (h : GeneralLinearGroup (Fin n) L)
    (f : MulAut (GeneralLinearGroup (Fin n) L)) (t : GeneralLinearGroup (Fin n) L) (z : Lˣ)
    (hs : (MulAut.conj t*f) (coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam))=
      GeneralLinearGroup.scalar _ z*coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam)) :
    ∃ (i₀ : Index L (inverseFrobenius F L) d n lam) (y : SpecialLinearGroup (Fin n) L),
      SpecialLinearGroup.toGL y=coordinate F L d n lam h
        (GeneralLinearCentralizerDeterminantR6.diagonalUnit _ L i₀ (GeneralLinearGroup.det t)⁻¹)*t ∧
      (MulAut.conj (SpecialLinearGroup.toGL y)*f) (coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ z*coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam) := by
  let i₀ := Classical.choice (index_nonempty L (inverseFrobenius F L) d n lam hn)
  obtain ⟨y,hy,hpoint⟩ := DiagonalSourceSpecialCorrectionR7.special_correction _ (Fin n) L
    (eigenvalue L (inverseFrobenius F L) d n lam) i₀ (coordinate F L d n lam h)
    (SourceConjugateNormDefectR7.Unitary.coordinate_det F L d n lam h) f t z hs
  exact ⟨i₀,y,hy,hpoint⟩
end Unitary
end Feit.SourceConjugateSpecialCorrectionR7
