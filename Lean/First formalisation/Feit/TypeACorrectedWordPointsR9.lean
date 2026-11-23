import Feit.TypeARecursiveLeviFramesR9
import Feit.TypeATorusForwardConjugationR8
import Feit.ProjectiveMatrixFrobeniusR7

/-! Actual corrected product automorphisms on GL and PGL points. The source
permutation is explicit, and the quotient square is proved on every GL lift.
All inverse coefficient operations occur only on algebraically closed field
points. No paired-domain definition or source applicability input is used. -/
noncomputable section
namespace Feit.TypeACorrectedWordPointsR9
open Matrix WeightCentralizerFrobeniusPowerR6

variable (J G : Type) [Group G]

/-- Target j receives the local automorphism at j applied to source s(j). -/
def productAut (s : Equiv.Perm J) (a : J → MulAut G) : MulAut (J → G) :=
  (MulEquiv.arrowCongr s.symm (MulEquiv.refl G)).trans (MulEquiv.piCongrRight a)

theorem productAut_apply (s : Equiv.Perm J) (a : J → MulAut G) (g : J → G) (j : J) :
    productAut J G s a g j=a j (g (s j)) := rfl

variable (I L : Type) [Fintype I] [DecidableEq I] [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

theorem ambient_polynomial (k : ℕ) (b : Bool) (e : Equiv.Perm I)
    (g : GeneralLinearGroup I L) :
    ambient I L e b (iterateFrobeniusEquiv L p k) g=
      TypeATorusForwardConjugationR8.matrixWord L I p k b e L g := by
  rw [TypeARecursiveLeviFramesR9.ambient_eq_frobenius]
  rfl

variable (s : Equiv.Perm J) (step : J → ℕ) (graph : J → Bool)
  (perm : J → Equiv.Perm I) (inner : J → GeneralLinearGroup I L)

def localAut (j : J) : MulAut (GeneralLinearGroup I L) :=
  MulAut.conj (inner j) * ambient I L (perm j) (graph j)
    (iterateFrobeniusEquiv L p (step j))

def primalAut : MulAut (J → GeneralLinearGroup I L) :=
  productAut J (GeneralLinearGroup I L) s (localAut J I L p step graph perm inner)

def dualAut : MulAut (J → ProjGenLinGroup I L) :=
  productAut J (ProjGenLinGroup I L) s
    (fun j => ProjectiveMatrixFrobeniusR7.automorphismHom I L
      (localAut J I L p step graph perm inner j))

theorem primal_square (g : J → GeneralLinearGroup I L) :
    primalAut J I L p s step graph perm inner g = fun j =>
      inner j * TypeATorusForwardConjugationR8.matrixWord L I p
        (step j) (graph j) (perm j) L (g (s j)) * (inner j)⁻¹ := by
  funext j
  change inner j * ambient I L (perm j) (graph j)
    (iterateFrobeniusEquiv L p (step j)) (g (s j)) * (inner j)⁻¹ = _
  rw [ambient_polynomial]

theorem dual_square (g : J → GeneralLinearGroup I L) :
    dualAut J I L p s step graph perm inner (fun j => ProjGenLinGroup.mk (g j)) =
      fun j => ProjGenLinGroup.mk (inner j *
        TypeATorusForwardConjugationR8.matrixWord L I p (step j) (graph j)
          (perm j) L (g (s j)) * (inner j)⁻¹) := by
  funext j
  change ProjectiveMatrixFrobeniusR7.automorphismHom I L
    (localAut J I L p step graph perm inner j) (ProjGenLinGroup.mk (g (s j))) = _
  rw [ProjectiveMatrixFrobeniusR7.automorphismHom_mk]
  exact congrArg ProjGenLinGroup.mk
    (congrFun (primal_square J I L p s step graph perm inner g) j)

end Feit.TypeACorrectedWordPointsR9
