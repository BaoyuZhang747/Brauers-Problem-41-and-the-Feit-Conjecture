import Feit.TypeAFramePolynomialConjugationR9
import Feit.TypeAMonomialTorusChartsR9

/-! The explicit finite-frame matrix family carries its literal reference
torus over every coefficient algebra. The bare opposite family uses the
same diagonal calculation with the inverse local permutation. No torus
existence or torus-square premise is introduced. -/
noncomputable section
namespace Feit.TypeAFramedReferenceTorusR9
open Matrix TypeATorusForwardConjugationR8
open ClassicalConcreteTorusBaseChangeR8 TypeAMonomialTorusChartsR9
variable (J I L : Type) [Fintype I] [DecidableEq I] [Field L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

theorem matrixWord_diagonal (k : ℕ) (b : Bool) (e : Equiv.Perm I)
    (A : Type) [CommRing A] [Algebra L A] (u : I → Aˣ) :
    matrixWord L I p k b e A (diagonalUnit A I u)=
      diagonalUnit A I (fun i => unitOperation A
        (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b (u (e.symm i))) :=
  frobenius_diagonal I A
    (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b e u

theorem product_diagonal (step : J → ℕ) (graph : J → Bool)
    (perm : J → Equiv.Perm I) (source : J → J)
    (A : Type) [CommRing A] [Algebra L A] (u : J → I → Aˣ) :
    (fun j => matrixWord L I p (step j) (graph j) (perm j) A
      (diagonalUnit A I (u (source j))))=
    (fun j => diagonalUnit A I (fun i => unitOperation A
      (SpecialLinearPolynomialActionsR8.scalarPower L p (step j) A)
      (graph j) (u (source j) ((perm j).symm i)))) := by
  funext j
  exact matrixWord_diagonal I L p (step j) (graph j) (perm j) A (u (source j))

theorem framed_diagonal (step : J → ℕ) (graph : J → Bool)
    (perm : J → Equiv.Perm I) (source : J → J) (H : J → GeneralLinearGroup I L)
    (A : Type) [CommRing A] [Algebra L A] (u : J → I → Aˣ) :
    TypeAFramePolynomialConjugationR9.polynomial J I L p step graph perm source H A
      (fun j => GeneralLinearGroup.map (algebraMap L A) (H j) *
        diagonalUnit A I (u j) * (GeneralLinearGroup.map (algebraMap L A) (H j))⁻¹)=
    (fun j => GeneralLinearGroup.map (algebraMap L A) (H j) *
      diagonalUnit A I (fun i => unitOperation A
        (SpecialLinearPolynomialActionsR8.scalarPower L p (step j) A)
        (graph j) (u (source j) ((perm j).symm i))) *
      (GeneralLinearGroup.map (algebraMap L A) (H j))⁻¹) := by
  rw [TypeAFramePolynomialConjugationR9.conjugation_square]
  funext j
  rw [matrixWord_diagonal]

end Feit.TypeAFramedReferenceTorusR9
