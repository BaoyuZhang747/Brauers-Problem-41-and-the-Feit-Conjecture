import Feit.ClassicalConcreteTorusEquivalenceR8
import Feit.SourceUnitaryConcretePrimalR7
import Feit.SourceUnitaryFlexibleDualR7
import Feit.GeometricSourceStandardDualR8
import Feit.VirtualFiberProductTransport

/- The SAME original Lang matrix identifies the whole source block datum
with the standard finite group. Its derived inverse-dual matrix sends the
actual reflected source parameter to the SAME original finite source point.
No toral-column naturality or series statement is used here. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceUnitaryStandardBlockCoordinatesR8
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open ClassicalBlockRationalDLInterfaceR7 FiniteFieldFixedMatricesR3
open ClassicalConcreteTorusEquivalenceR8
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (alpha : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (w : Index L (inverseFrobenius F L) d n alpha → ℤ)
  (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n alpha i)=
    w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n alpha j) ↔ w i=w j)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
local notation "D₀" => GeometricSourceUnitaryTorusPairR8.datum F L n hn
local notation "D" => SourceUnitaryConcreteDualR7.datum F L d n alpha hn w hw
local notation "v" => SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n alpha
local notation "W" => SourceUnitaryInverseDualParameterR7.weights F L d n alpha w
local notation "hW" => SourceStandardFrobeniusIndexR7.transfer_fibers
  (SourceUnitaryFixedReindexR6.indexEquiv F L d n alpha)
  (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n alpha) w hw
local notation "H" => SourceUnitaryLangDescentR6.solution F L d n alpha hn hLang

theorem primal_equation :
    permutationUnit L (1 : Equiv.Perm (Fin n)) * matrixAction L (qFrobeniusEquiv F L) true
      (SourceUnitaryLangDescentR6.solution F L d n alpha hn hLang) =
      SourceUnitaryLangDescentR6.solution F L d n alpha hn hLang *
        permutationUnit L (SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n alpha) := by
  have h := SourceStandardFrobeniusIndexR7.Unitary.solution_standardF F L d n alpha hn hLang
  rw [StandardUnitaryFixedPointsR6.standardF_apply] at h
  simpa [matrixAction,permutationUnit] using h

variable (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (iK : K →ₐ[F] L)

theorem primal_equiv :
    primalEquiv F L D₀ v W hW H (primal_equation F L d n alpha hn hLang) =
      (SourceUnitaryConcretePrimalR7.standardEquiv F L d n alpha hn w hw hLang K hquad iK).trans
        (GeometricSourceStandardRationalR8.unitaryEquiv F L n hn K hquad iK) := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  exact (SourceUnitaryConcretePrimalR7.standard_embedding F L d n alpha hn w hw hLang K hquad iK g).symm

theorem character_pullback (chi : Irr (CenteredStandardSpecialUnitaryR3.standardSU F K hquad n)) :
    VirtualFiberProduct.pullbackIrr
      (primalEquiv F L D₀ v W hW H (primal_equation F L d n alpha hn hLang))
      (VirtualFiberProduct.pullbackIrr (GeometricSourceStandardRationalR8.unitaryEquiv F L n hn K hquad iK).symm chi) =
    VirtualFiberProduct.pullbackIrr
      (SourceUnitaryConcretePrimalR7.standardEquiv F L d n alpha hn w hw hLang K hquad iK) chi := by
  apply Irr.ext
  intro g
  simp only [VirtualFiberProduct.pullbackIrr_apply]
  apply congrArg (fun x => chi x)
  apply (GeometricSourceStandardRationalR8.unitaryEquiv F L n hn K hquad iK).injective
  rw [MulEquiv.apply_symm_apply]
  exact congrArg (fun E => E g) (primal_equiv F L d n alpha hn w hw hLang K hquad iK)

def upperParameter (r : Equiv.Perm (Fin n))
    (hr : r*SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n alpha*r⁻¹=
      (SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n alpha)⁻¹) : rationalDual F L D false :=
  ⟨SourceUnitaryFlexibleDualR7.parameter F L d n alpha r,
    SourceUnitaryFlexibleDualR7.parameter_fixed F L d n alpha r hr⟩

theorem dual_parameter (r : Equiv.Perm (Fin n))
    (hr : r*SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n alpha*r⁻¹=
      (SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n alpha)⁻¹) :
    dualEquiv F L D₀ v W hW 1 r (by change (1 : Equiv.Perm (Fin n))*1*1⁻¹=1⁻¹; simp) hr H
      (primal_equation F L d n alpha hn hLang)
      (upperParameter F L d n alpha hn w hw r hr) =
    GeometricSourceStandardDualR8.unitaryMap F L n hn K hquad iK
      (SourceUnitaryLangDescentR6.sourcePoint F L d n alpha hn hLang K hquad iK) := by
  apply Subtype.ext
  change ProjGenLinGroup.mk (MatrixInverseDualConjugacyR8.dualMatrix (Fin n) L 1 r H) *
      ProjGenLinGroup.mk (SourceUnitaryFlexibleDualR7.dualMatrix F L d n alpha r) *
      (ProjGenLinGroup.mk (MatrixInverseDualConjugacyR8.dualMatrix (Fin n) L 1 r H))⁻¹ =
    ProjGenLinGroup.mk (unitEmbedding iK.toRingHom
      (SourceUnitaryLangDescentR6.sourcePoint F L d n alpha hn hLang K hquad iK).val)
  rw [←map_inv,←map_mul,←map_mul,SourceUnitaryLangDescentR6.sourcePoint_embedding]
  apply congrArg ProjGenLinGroup.mk
  rw [SourceUnitaryFlexibleDualR7.dualMatrix,BlockReversalMatrixTransportR7.reindex_conjugation]
  simp only [MatrixInverseDualConjugacyR8.dualMatrix,permutationUnit,map_one,one_mul]
  simp only [SourceUnitaryInverseDualParameterR7.primalMatrix]
  group

end Feit.SourceUnitaryStandardBlockCoordinatesR8
