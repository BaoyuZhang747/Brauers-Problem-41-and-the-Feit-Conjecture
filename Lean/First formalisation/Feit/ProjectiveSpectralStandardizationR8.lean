import Feit.RationalSemisimpleSpectralDataR8
import Feit.InnerTwistFixedCoordinatesR6
import Feit.FiniteClassicalLangStatementR6

/-! Actual standardization of a projective semisimple parameter with arbitrary
monomial Frobenius. The SAME ambient matrix Lang solution transports both the
full Frobenius action and the parameter. This is an input-free coordinate
argument after the explicitly supplied registered ambient matrix Lang clause. -/
noncomputable section
open scoped Classical
namespace Feit.ProjectiveSpectralStandardizationR8
open Matrix MatrixPermutationConjugationR3 ProjectiveDiagonalCentralizerR6
open StandardUnitaryMatrixActionsR7 WeightCentralizerFrobeniusPowerR6
open ProjectiveMatrixFrobeniusR7 InnerTwistFixedCoordinatesR6
open FiniteFieldFixedMatricesR3 FiniteClassicalLangStatementR6
variable (I L:Type*) [Fintype I] [DecidableEq I] [Field L]

theorem projective_intertwines (e:Equiv.Perm I) (b:Bool) (sigma:L≃+*L)
    (T:GeneralLinearGroup I L) (hT:T⁻¹*matrixAction L sigma b T=permutationUnit L e)
    (s:ProjGenLinGroup I L) :
    action I L 1 b sigma (ProjGenLinGroup.mk T*s*(ProjGenLinGroup.mk T)⁻¹)=
      ProjGenLinGroup.mk T*action I L e b sigma s*(ProjGenLinGroup.mk T)⁻¹ := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective s
  have hp : permutationUnit L (1:Equiv.Perm I)=(1:GeneralLinearGroup I L) := map_one _
  rw [←map_inv,←map_mul,←map_mul,action_mk,SourceOptionalWordMatrixR8.ambient_eq,
    hp,inv_one,one_mul,mul_one]
  rw [conjugation_intertwines (matrixAction L sigma b) (permutationUnit L e) T hT,
    innerTwist_apply,←SourceOptionalWordMatrixR8.ambient_eq,map_mul,map_mul,map_inv,←action_mk]

theorem semisimple_conjugate (T:GeneralLinearGroup I L) (s:ProjGenLinGroup I L)
    (hs:∃k:GeneralLinearGroup I L,∃mu:I→Lˣ,
      s=ProjGenLinGroup.mk (k*diagonalUnit L I mu*k⁻¹)) :
    ∃k:GeneralLinearGroup I L,∃mu:I→Lˣ,
      ProjGenLinGroup.mk T*s*(ProjGenLinGroup.mk T)⁻¹=
        ProjGenLinGroup.mk (k*diagonalUnit L I mu*k⁻¹) := by
  obtain ⟨k,mu,rfl⟩ := hs
  refine ⟨T*k,mu,?_⟩
  rw [←map_inv,←map_mul,←map_mul]
  congr 1
  group

end Feit.ProjectiveSpectralStandardizationR8

namespace Feit.ProjectiveSpectralStandardizationR8
open Matrix MatrixPermutationConjugationR3 ProjectiveDiagonalCentralizerR6
open StandardUnitaryMatrixActionsR7 ProjectiveMatrixFrobeniusR7
open FiniteFieldFixedMatricesR3 FiniteClassicalLangStatementR6
variable (F L:Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n:ℕ) (hn:0<n) (e:Equiv.Perm (Fin n))

include hn in
theorem linear_standardization (hLang:LinearStatement F L)
    (s:ProjGenLinGroup (Fin n) L)
    (hs:action (Fin n) L e false (qFrobeniusEquiv F L) s=s)
    (hsemi:∃k:GeneralLinearGroup (Fin n) L,∃mu:Fin n→Lˣ,
      s=ProjGenLinGroup.mk (k*diagonalUnit L (Fin n) mu*k⁻¹)) :
    ∃T:GeneralLinearGroup (Fin n) L,
      T⁻¹*matrixAction L (qFrobeniusEquiv F L) false T=permutationUnit L e ∧
      action (Fin n) L 1 false (qFrobeniusEquiv F L)
        (ProjGenLinGroup.mk T*s*(ProjGenLinGroup.mk T)⁻¹)=
        ProjGenLinGroup.mk T*s*(ProjGenLinGroup.mk T)⁻¹ ∧
      ∃k:GeneralLinearGroup (Fin n) L,∃mu:Fin n→Lˣ,
        ProjGenLinGroup.mk T*s*(ProjGenLinGroup.mk T)⁻¹=
          ProjGenLinGroup.mk (k*diagonalUnit L (Fin n) mu*k⁻¹) := by
  obtain ⟨T,hT⟩ := hLang n hn (permutationUnit L e)
  refine ⟨T,hT,?_,semisimple_conjugate (Fin n) L T s hsemi⟩
  rw [projective_intertwines (Fin n) L e false (qFrobeniusEquiv F L) T hT,hs]

include hn in
theorem unitary_standardization (hLang:UnitaryStatement F L)
    (s:ProjGenLinGroup (Fin n) L)
    (hs:action (Fin n) L e true (qFrobeniusEquiv F L) s=s)
    (hsemi:∃k:GeneralLinearGroup (Fin n) L,∃mu:Fin n→Lˣ,
      s=ProjGenLinGroup.mk (k*diagonalUnit L (Fin n) mu*k⁻¹)) :
    ∃T:GeneralLinearGroup (Fin n) L,
      T⁻¹*matrixAction L (qFrobeniusEquiv F L) true T=permutationUnit L e ∧
      action (Fin n) L 1 true (qFrobeniusEquiv F L)
        (ProjGenLinGroup.mk T*s*(ProjGenLinGroup.mk T)⁻¹)=
        ProjGenLinGroup.mk T*s*(ProjGenLinGroup.mk T)⁻¹ ∧
      ∃k:GeneralLinearGroup (Fin n) L,∃mu:Fin n→Lˣ,
        ProjGenLinGroup.mk T*s*(ProjGenLinGroup.mk T)⁻¹=
          ProjGenLinGroup.mk (k*diagonalUnit L (Fin n) mu*k⁻¹) := by
  obtain ⟨T,hT⟩ := hLang n hn (permutationUnit L e)
  refine ⟨T,hT,?_,semisimple_conjugate (Fin n) L T s hsemi⟩
  rw [projective_intertwines (Fin n) L e true (qFrobeniusEquiv F L) T hT,hs]

end Feit.ProjectiveSpectralStandardizationR8
