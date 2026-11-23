import Feit.TypeADiagonalMatrixWordR8
import Feit.SpecialLinearFrobeniusConjugacySchemeR8

/-! Actual forward transport of conjugate diagonal tori under an inner
corrected polynomial matrix word. The new conjugator is c times the forward
image of H. These all-algebra identities assert no raw scheme-theoretic
inverse-image equality and use no inverse Frobenius morphism. -/
noncomputable section
open Matrix
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeATorusForwardConjugationR8
open TypeADiagonalLatticesR8 TypeABlockMatrixRootsR8 TypeADiagonalFrobeniusR8
open SpecialLinearConjugateCoordinatesR7 SpecialLinearFrobeniusConjugacySchemeR8
variable (K I : Type) [Field K] [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] [CharP K p] (r : ℕ) (b : Bool) (e : Equiv.Perm I)
variable (A : Type) [CommRing A] [Algebra K A]

def matrixWord : GeneralLinearGroup I A→*GeneralLinearGroup I A :=
  MatrixSemilinearBaseChangeR8.frobenius I A
    (SpecialLinearPolynomialActionsR8.scalarPower K p r A) b e

def forwardConjugator (c H : GeneralLinearGroup I A) : GeneralLinearGroup I A :=
  c*matrixWord K I p r b e A H

theorem operation_toGL_local (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.toGL (operation K I p r b A e g)=
      matrixWord K I p r b e A (SpecialLinearGroup.toGL g) := by
  have hpower : SpecialLinearGroup.toGL (SpecialLinearPolynomialActionsR8.power K I p r A g)=
      GeneralLinearGroup.map (SpecialLinearPolynomialActionsR8.scalarPower K p r A)
        (SpecialLinearGroup.toGL g) := Units.ext rfl
  have hreindex (s : SpecialLinearGroup I A) :
      SpecialLinearGroup.toGL (SpecialLinearCorrectedGraphR6.reindex I A e s)=
        Units.mapEquiv (Matrix.reindexRingEquiv A e).toMulEquiv (SpecialLinearGroup.toGL s) :=
    Units.ext rfl
  cases b
  · change SpecialLinearGroup.toGL (SpecialLinearCorrectedGraphR6.reindex I A e
      (SpecialLinearPolynomialActionsR8.power K I p r A g))=_
    rw [hreindex,hpower]
    exact MatrixPermutationConjugationR3.reindex_units_eq_conjugation A e _
  · change SpecialLinearGroup.toGL (SpecialLinearCorrectedGraphR6.corrected I A e
      (SpecialLinearPolynomialActionsR8.power K I p r A g))=_
    rw [SpecialLinearCorrectedGraphR6.corrected_toGL,
      GeneralLinearCorrectedGraphR6.corrected_conjugation,hpower]
    rfl

theorem operation_conjugation (H : GeneralLinearGroup I A) (g : SpecialLinearGroup I A) :
    operation K I p r b A e (conjugation I A H g)=
      conjugation I A (matrixWord K I p r b e A H) (operation K I p r b A e g) := by
  apply SpecialLinearGroup.toGL_injective
  rw [operation_toGL_local,conjugation_toGL,conjugation_toGL,operation_toGL_local]
  exact map_mul (matrixWord K I p r b e A) (H*SpecialLinearGroup.toGL g) H⁻¹ |>.trans
    (by rw [map_mul,map_inv])

theorem conjugation_comp (c H : GeneralLinearGroup I A) (g : SpecialLinearGroup I A) :
    conjugation I A c (conjugation I A H g)=conjugation I A (c*H) g := by
  apply SpecialLinearGroup.toGL_injective
  rw [conjugation_toGL,conjugation_toGL,conjugation_toGL]
  group

theorem forward_diagonal (c H : GeneralLinearGroup I A) (t : DiagonalSL I Aˣ) :
    conjugation I A c
      (operation K I p r b A e (conjugation I A H (diagonal I A t)))=
      conjugation I A (forwardConjugator K I p r b e A c H)
        (diagonal I A (specialPointMap I e
          (if b then -(p^r:ℤ) else (p^r:ℤ)) Aˣ t)) := by
  rw [operation_conjugation,conjugation_comp]
  apply congrArg (conjugation I A (forwardConjugator K I p r b e A c H))
  exact TypeADiagonalMatrixWordR8.word_diagonal K I p r A b e t

theorem matrixWord_natural (B : Type) [CommRing B] [Algebra K B]
    (f : A→ₐ[K]B) (H : GeneralLinearGroup I A) :
    matrixWord K I p r b e B (GeneralLinearGroup.map f.toRingHom H)=
      GeneralLinearGroup.map f.toRingHom (matrixWord K I p r b e A H) := by
  change _*(MatrixSemilinearBaseChangeR8.word I B
    (SpecialLinearPolynomialActionsR8.scalarPower K p r B) b
      (GeneralLinearGroup.map f.toRingHom H))*_=
    GeneralLinearGroup.map f.toRingHom (_*_*_)
  rw [map_mul,map_mul,map_inv,
    MatrixSemilinearBaseChangeR8.permutation_map,
    MatrixSemilinearBaseChangeR8.word_natural I A B
      (SpecialLinearPolynomialActionsR8.scalarPower K p r A)
      (SpecialLinearPolynomialActionsR8.scalarPower K p r B) f.toRingHom
      (fun x=>(map_pow f x (p^r)).symm)]

theorem forwardConjugator_natural (B : Type) [CommRing B] [Algebra K B]
    (f : A→ₐ[K]B) (c H : GeneralLinearGroup I A) :
    forwardConjugator K I p r b e B
      (GeneralLinearGroup.map f.toRingHom c) (GeneralLinearGroup.map f.toRingHom H)=
      GeneralLinearGroup.map f.toRingHom (forwardConjugator K I p r b e A c H) := by
  change _*matrixWord K I p r b e B (GeneralLinearGroup.map f.toRingHom H)=_
  change _*matrixWord K I p r b e B (GeneralLinearGroup.map f.toRingHom H)=
    GeneralLinearGroup.map f.toRingHom (c*matrixWord K I p r b e A H)
  rw [matrixWord_natural,map_mul]

end Feit.TypeATorusForwardConjugationR8
