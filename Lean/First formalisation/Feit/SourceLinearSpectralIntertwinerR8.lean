import Feit.SpectralSourceIntertwinerR8
import Feit.SourceLinearFlexibleDualR7
import Feit.SourceLinearSpectralConjugacyR8

/-! The SAME original source Lang solution and actual finite conjugator
supply the matrix intertwiner. Its derived dual conjugation carries the
literal reflected source parameter to the normalization's original target.
No cross-datum character or series identity is asserted. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearSpectralIntertwinerR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 FiniteClassicalLangStatementR6
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : LinearStatement F L)
  (re : Equiv.Perm (Fin n)) (T : GeneralLinearGroup (Fin n) L) (u : GeneralLinearGroup (Fin n) F)

def primalMatrix : GeneralLinearGroup (Fin n) L :=
  SpectralSourceIntertwinerR8.primalMatrix (Fin n) L re T (unitEmbedding (algebraMap F L) u)
    (SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang)

theorem primal_equation (e : Equiv.Perm (Fin n))
    (hT : T⁻¹*matrixAction L (qFrobeniusEquiv F L) false T=permutationUnit L e⁻¹)
    (he : re*e*re⁻¹=e⁻¹) :
    permutationUnit L e*matrixAction L (qFrobeniusEquiv F L) false
      (primalMatrix F L d n lam hn hLang re T u)=
    primalMatrix F L d n lam hn hLang re T u*
      permutationUnit L (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam) := by
  have hU := (StandardLinearFixedPointsR6.equiv F L n u).property
  have hH := SourceStandardFrobeniusIndexR7.Linear.conjugator_coefficients F L d n lam hn hLang
  exact SpectralSourceIntertwinerR8.primal_equation (Fin n) L e
    (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam) re false
    (qFrobeniusEquiv F L) T (unitEmbedding (algebraMap F L) u)
    (SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang) hT hU hH he

theorem parameter_transport (rp : Equiv.Perm (Fin n)) :
    let C := MatrixInverseDualConjugacyR8.dualMatrix (Fin n) L re rp
      (primalMatrix F L d n lam hn hLang re T u)
    C*SourceLinearFlexibleDualR7.dualMatrix F L d n lam rp*C⁻¹=
      T⁻¹*unitEmbedding (algebraMap F L) (u*SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang*u⁻¹)*T := by
  dsimp only
  rw [SourceLinearFlexibleDualR7.dualMatrix,
    BlockReversalMatrixTransportR7.reindex_conjugation]
  rw [map_mul,map_mul,map_inv,SourceLinearLangChoiceR6.sourcePoint_embedding]
  exact SpectralSourceIntertwinerR8.parameter_transport (Fin n) L re rp T
    (unitEmbedding (algebraMap F L) u) (SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang) _

end Feit.SourceLinearSpectralIntertwinerR8
