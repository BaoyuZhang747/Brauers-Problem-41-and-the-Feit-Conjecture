import Feit.ClassicalConcreteToralEvaluationR8
import Feit.ClassicalDualTorusCoordinatesR8

/-! The registered intrinsic toral duality is compatible with the actual
cross-datum torus maps on EVERY rational torus point. All common-root and
lattice coordinates are constructed; no equality-of-pairings premise is
supplied. Toral DL-column naturality remains a separate old theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Feit.ClassicalConcreteToralCompatibilityR8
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
theorem dualCharacter_eq (T : TorusPair F L Ds false)
    (s : dualTorusPoints F L Ds false T) (t : torusPoints F L Ds false T) :
    U.dualCharacter D false (TT T)
      (dualTorusMap F L D p w hw re rp he hp C hC T s)
      (torusMap F L D p w hw re rp he hp C hC T t)=
      U.dualCharacter Ds false T s t := by
  obtain ⟨h,hh,hcop,xi,hxi,a,b,hs,hlattice⟩ :=
    ClassicalDualTorusCoordinatesR8.exists_lattice_coordinates F L ell psi Ds false T s
  obtain ⟨u,ht,hprod,hu⟩ := ClassicalTorusCoordinatesR8.exists_primal_coordinates F L Ds false T t
  exact ClassicalConcreteToralEvaluationR8.evaluation F L ell psi U hEval D p w hw re rp he hp C hC
    T h xi a b 0 u s t hh hcop hxi hlattice hs ht hprod

include hEval in
theorem character_square (T : TorusPair F L Ds false) (s : dualTorusPoints F L Ds false T) :
    (U.dualCharacter D false (TT T) (dualTorusMap F L D p w hw re rp he hp C hC T s)).comp
      (torusMap F L D p w hw re rp he hp C hC T)=U.dualCharacter Ds false T s := by
  apply MonoidHom.ext
  intro t
  exact dualCharacter_eq F L ell psi U hEval D p w hw re rp he hp C hC T s t

end Feit.ClassicalConcreteToralCompatibilityR8
