import Feit.TypeALeviResidualBaseChangeR9
import Feit.TypeAFramePolynomialConjugationR9

/-! WORK ONLY. Literal adjacent original frame equations determine the
normalized inner corrections and hence the full all-algebra product square.
The proof covers arbitrary matrices, not only torus points. The original
internal and wrap equations must be supplied by their SAME selected witness;
no inverse coefficient Frobenius or new source input is used. -/
noncomputable section
namespace Feit.TypeAOriginalFramePolynomialSquareR10
open Matrix MatrixPermutationConjugationR3 MatrixSemilinearBaseChangeR8
open TypeATorusForwardConjugationR8 TypeAFramePolynomialConjugationR9

variable (I L : Type) [Fintype I] [DecidableEq I] [Field L]

theorem frame_residual (f : L →+* L) (b : Bool) (v : Equiv.Perm I)
    (C Y Hs Ht : GeneralLinearGroup I L)
    (hstep : Y*word I L f b (C*Hs)=C*Ht*permutationUnit L v) :
    C⁻¹*Y*word I L f b C=
      (Ht*(frobenius I L f b v Hs)⁻¹)*permutationUnit L v := by
  rw [map_mul] at hstep
  change C⁻¹*Y*word I L f b C=
    (Ht*(permutationUnit L v*word I L f b Hs*(permutationUnit L v)⁻¹)⁻¹)*
      permutationUnit L v
  calc
    _=C⁻¹*(Y*(word I L f b C*word I L f b Hs))*(word I L f b Hs)⁻¹ := by group
    _=C⁻¹*(C*Ht*permutationUnit L v)*(word I L f b Hs)⁻¹ := by rw [hstep]
    _=_ := by group

variable [IsAlgClosed L] (p : ℕ) [Fact p.Prime] [CharP L p]

theorem polynomial_frame_residual (k : ℕ) (b : Bool) (v : Equiv.Perm I)
    (C Y Hs Ht : GeneralLinearGroup I L)
    (hstep : Y*StandardUnitaryMatrixActionsR7.matrixAction L
      (iterateFrobeniusEquiv L p k) b (C*Hs)=C*Ht*permutationUnit L v) :
    C⁻¹*Y*StandardUnitaryMatrixActionsR7.matrixAction L
      (iterateFrobeniusEquiv L p k) b C=
      (Ht*(matrixWord L I p k b v L Hs)⁻¹)*permutationUnit L v := by
  have hs : Y*word I L (iterateFrobeniusEquiv L p k).toRingHom b (C*Hs)=
      C*Ht*permutationUnit L v := by
    simpa only [word_field] using hstep
  have hf : SpecialLinearPolynomialActionsR8.scalarPower L p k L=
      (iterateFrobeniusEquiv L p k).toRingHom := by
    ext z
    rfl
  simpa only [word_field, matrixWord, hf] using
    frame_residual I L (iterateFrobeniusEquiv L p k).toRingHom b v C Y Hs Ht hs

variable (J : Type) (step : J → ℕ) (graph : J → Bool)
  (perm : J → Equiv.Perm I) (source : J → J)
  (C : GeneralLinearGroup I L) (Y H : J → GeneralLinearGroup I L)
  (hstep : ∀j, Y j*StandardUnitaryMatrixActionsR7.matrixAction L
    (iterateFrobeniusEquiv L p (step j)) (graph j) (C*H (source j))=
      C*H j*permutationUnit L (perm j))

include hstep in
theorem product_square (A : Type) [CommRing A] [Algebra L A]
    (g : J → GeneralLinearGroup I A) :
    (fun j=>GeneralLinearGroup.map (algebraMap L A) (Y j)*
      matrixWord L I p (step j) (graph j) 1 A
        (GeneralLinearGroup.map (algebraMap L A) C*g (source j)*
          (GeneralLinearGroup.map (algebraMap L A) C)⁻¹)*
      (GeneralLinearGroup.map (algebraMap L A) (Y j))⁻¹)=
    (fun j=>GeneralLinearGroup.map (algebraMap L A) C*
      polynomial J I L p step graph perm source H A g j*
      (GeneralLinearGroup.map (algebraMap L A) C)⁻¹) := by
  funext j
  have hr : C⁻¹*Y j*StandardUnitaryMatrixActionsR7.matrixAction L
      (iterateFrobeniusEquiv L p (step j)) (graph j) C=
      inner J I L p step graph perm source H j*permutationUnit L (perm j) :=
    polynomial_frame_residual I L p (step j) (graph j) (perm j)
      C (Y j) (H (source j)) (H j) (hstep j)
  exact TypeALeviResidualBaseChangeR9.polynomial_conjugation_square
    (I:=I) (L:=L) (b:=graph j) (v:=perm j) (C:=C) (Y:=Y j)
    (R:=inner J I L p step graph perm source H j) (A:=A) (p:=p) (k:=step j)
    (hpoly:=hr) (g (source j))

end Feit.TypeAOriginalFramePolynomialSquareR10
