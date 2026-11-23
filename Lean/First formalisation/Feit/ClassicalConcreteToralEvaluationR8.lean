import Feit.ClassicalConcreteTorusPointsR8
import Feit.ClassicalToralDualityEvaluationInterfaceR7

/-! The registered SAME-psi lattice evaluation gives equality on the
actual transported torus points, using identical coordinates. The integer
lattice equation, positive root and determinant-one coordinates remain
visible; no cross-datum toral-column naturality is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Feit.ClassicalConcreteToralEvaluationR8
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 ClassicalBlockRationalDLInterfaceR7
open ClassicalToralDualityEvaluationInterfaceR7 ProjectiveDiagonalCentralizerR6
open ClassicalConcreteTorusTransportR8 ClassicalConcreteTorusPointsR8
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (ell : ℕ) [Fact ell.Prime] [CharP L ell]
  (psi : SourceFiniteFieldConventionR5.Convention L ell)
  (U : PublishedSource F L ell psi) (hEval : ToralDualityEvaluationInput F L ell psi U)
  (D : BlockDatum F L) (p : Equiv.Perm (Fin D.n)) (w : Fin D.n → ℤ)
  (hw : ∀i j,w (p i)=w (p j) ↔ w i=w j)
  (re rp : Equiv.Perm (Fin D.n))
  (he : re*D.permutation*re⁻¹=D.permutation⁻¹) (hp : rp*p*rp⁻¹=p⁻¹)
  (C : GeneralLinearGroup (Fin D.n) L)
  (hC : permutationUnit L D.permutation*matrixAction L (qFrobeniusEquiv F L) D.graph C=
    C*permutationUnit L p)
local notation "Ds" => ClassicalBlockConcreteDatumR7.blockDatum F L D.n D.positive p D.graph w hw
local notation "TT" => transportTorus F L D p w hw re rp he hp C hC

include hEval in
theorem evaluation (T : TorusPair F L Ds false)
    (h : ℕ) (xi : Lˣ) (a b : Fin D.n → ℤ) (c : ℤ) (u : Fin D.n → Lˣ)
    (s : dualTorusPoints F L Ds false T) (t : torusPoints F L Ds false T)
    (hh : 0<h) (hcop : h.Coprime ell)
    (hxi : (psi xi).val=SignedComplexRootsR4.root (h:ℤ))
    (hlattice : ∀i,signedCard F D.graph*a (T.permutation i)-a i=(h:ℤ)*b i+c)
    (hs : s.val.val=ProjGenLinGroup.mk
      ((show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)*diagonalUnit L (Fin D.n) (fun i=>xi^a i)*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)⁻¹))
    (ht : t.val.val=(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)*diagonalUnit L (Fin D.n) u*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)⁻¹)
    (hprod : (∏i,u i)=1) :
    U.dualCharacter D false (TT T)
      (dualTorusMap F L D p w hw re rp he hp C hC T s)
      (torusMap F L D p w hw re rp he hp C hC T t)=
      U.dualCharacter Ds false T s t := by
  have ht' : (torusMap F L D p w hw re rp he hp C hC T t).val.val=
      (TT T).primalConjugator*diagonalUnit L (Fin D.n) u*(TT T).primalConjugator⁻¹ := by
    rw [torusMap_val,ht]
    exact (primal_coordinates F L D p w hw re rp he hp C hC T u).symm
  have hs' : (dualTorusMap F L D p w hw re rp he hp C hC T s).val.val=
      ProjGenLinGroup.mk ((TT T).dualConjugator*
        diagonalUnit L (Fin D.n) (fun i=>xi^a i)*(TT T).dualConjugator⁻¹) := by
    rw [dualTorusMap_val,hs,←map_inv,←map_mul,←map_mul]
    exact congrArg ProjGenLinGroup.mk
      (dual_coordinates F L D p w hw re rp he hp C hC T (fun i=>xi^a i)).symm
  exact (hEval D false (TT T) h xi a b c u _ _ hh hcop hxi hlattice hs' ht' hprod).trans
    (hEval Ds false T h xi a b c u s t hh hcop hxi hlattice hs ht hprod).symm

end Feit.ClassicalConcreteToralEvaluationR8
