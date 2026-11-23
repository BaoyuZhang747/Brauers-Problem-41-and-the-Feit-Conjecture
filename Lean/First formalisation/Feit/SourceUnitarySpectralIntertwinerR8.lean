import Feit.SpectralSourceIntertwinerR8
import Feit.SourceUnitaryFlexibleDualR7
import Feit.SourceUnitarySpectralConjugacyR8

/-! The SAME original source Lang solution and actual finite conjugator
supply the matrix intertwiner. Its derived dual conjugation carries the
literal reflected source parameter to the normalization's original target.
No cross-datum character or series identity is asserted. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitarySpectralIntertwinerR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 FiniteClassicalLangStatementR6
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : UnitaryStatement F L) (K : Type*) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (iK : K →ₐ[F] L)
  (re : Equiv.Perm (Fin n)) (T : GeneralLinearGroup (Fin n) L) (u : CenteredStandardUnitaryGroupR3.standardGU F K hquad n)

def primalMatrix : GeneralLinearGroup (Fin n) L :=
  SpectralSourceIntertwinerR8.primalMatrix (Fin n) L re T (unitEmbedding iK.toRingHom u.val)
    (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)

theorem primal_equation (e : Equiv.Perm (Fin n))
    (hT : T⁻¹*matrixAction L (qFrobeniusEquiv F L) true T=permutationUnit L e⁻¹)
    (he : re*e*re⁻¹=e⁻¹) :
    permutationUnit L e*matrixAction L (qFrobeniusEquiv F L) true
      (primalMatrix F L d n lam hn hLang K hquad iK re T u)=
    primalMatrix F L d n lam hn hLang K hquad iK re T u*
      permutationUnit L (SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam) := by
  have hF : StandardUnitaryFixedPointsR6.standardF F L n=matrixAction L (qFrobeniusEquiv F L) true := by
    ext g
    rw [StandardUnitaryFixedPointsR6.standardF_apply]
    rfl
  have hU := (StandardUnitaryFixedPointsR6.equiv F L n K hquad iK u).property
  change StandardUnitaryFixedPointsR6.standardF F L n _=_ at hU
  rw [hF] at hU
  have hH := SourceStandardFrobeniusIndexR7.Unitary.solution_standardF F L d n lam hn hLang
  rw [hF] at hH
  exact SpectralSourceIntertwinerR8.primal_equation (Fin n) L e
    (SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam) re true
    (qFrobeniusEquiv F L) T (unitEmbedding iK.toRingHom u.val)
    (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang) hT hU hH he

theorem parameter_transport (rp : Equiv.Perm (Fin n)) :
    let C := MatrixInverseDualConjugacyR8.dualMatrix (Fin n) L re rp
      (primalMatrix F L d n lam hn hLang K hquad iK re T u)
    C*SourceUnitaryFlexibleDualR7.dualMatrix F L d n lam rp*C⁻¹=
      T⁻¹*unitEmbedding iK.toRingHom (u*SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad iK*u⁻¹).val*T := by
  dsimp only
  rw [SourceUnitaryFlexibleDualR7.dualMatrix,
    BlockReversalMatrixTransportR7.reindex_conjugation]
  change _=T⁻¹*unitEmbedding iK.toRingHom (u.val*(SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad iK).val*u.val⁻¹)*T
  rw [map_mul,map_mul,map_inv,SourceUnitaryLangDescentR6.sourcePoint_embedding]
  exact SpectralSourceIntertwinerR8.parameter_transport (Fin n) L re rp T
    (unitEmbedding iK.toRingHom u.val) (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang) _

end Feit.SourceUnitarySpectralIntertwinerR8
