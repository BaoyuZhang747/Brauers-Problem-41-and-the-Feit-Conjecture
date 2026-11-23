import Feit.ClassicalConcreteTorusEquivalenceR8
import Feit.SourceLinearConcretePrimalR7
import Feit.SourceLinearFlexibleDualR7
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
namespace Feit.SourceLinearStandardBlockCoordinatesR8
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open ClassicalBlockRationalDLInterfaceR7 FiniteFieldFixedMatricesR3
open ClassicalConcreteTorusEquivalenceR8
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (alpha : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (w : Index L (scalarFrobenius F L) d n alpha → ℤ)
  (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n alpha i)=
    w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n alpha j) ↔ w i=w j)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
local notation "D₀" => GeometricSourceLinearTorusPairR7.datum F L n hn
local notation "D" => SourceLinearConcreteDualR7.datum F L d n alpha hn w hw
local notation "v" => SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n alpha
local notation "W" => SourceLinearInverseDualParameterR7.weights F L d n alpha w
local notation "hW" => SourceStandardFrobeniusIndexR7.transfer_fibers
  (SourceLinearFixedReindexR6.indexEquiv F L d n alpha)
  (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n alpha) w hw
local notation "H" => SourceLinearLangChoiceR6.conjugator F L d n alpha hn hLang

theorem primal_equation :
    permutationUnit L (1 : Equiv.Perm (Fin n)) * matrixAction L (qFrobeniusEquiv F L) false
      (SourceLinearLangChoiceR6.conjugator F L d n alpha hn hLang) =
      SourceLinearLangChoiceR6.conjugator F L d n alpha hn hLang *
        permutationUnit L (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n alpha) := by
  simpa [matrixAction,permutationUnit] using
    SourceStandardFrobeniusIndexR7.Linear.conjugator_coefficients F L d n alpha hn hLang

theorem primal_equiv :
    primalEquiv F L D₀ v W hW H (primal_equation F L d n alpha hn hLang) =
      (SourceLinearConcretePrimalR7.standardEquiv F L d n alpha hn w hw hLang).trans
        (GeometricSourceStandardRationalR8.linearEquiv F L n hn) := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  exact (SourceLinearConcretePrimalR7.standard_embedding F L d n alpha hn w hw hLang g).symm

theorem character_pullback (chi : Irr (SpecialLinearGroup (Fin n) F)) :
    VirtualFiberProduct.pullbackIrr
      (primalEquiv F L D₀ v W hW H (primal_equation F L d n alpha hn hLang))
      (VirtualFiberProduct.pullbackIrr (GeometricSourceStandardRationalR8.linearEquiv F L n hn).symm chi) =
    VirtualFiberProduct.pullbackIrr
      (SourceLinearConcretePrimalR7.standardEquiv F L d n alpha hn w hw hLang) chi := by
  apply Irr.ext
  intro g
  simp only [VirtualFiberProduct.pullbackIrr_apply]
  apply congrArg (fun x => chi x)
  apply (GeometricSourceStandardRationalR8.linearEquiv F L n hn).injective
  rw [MulEquiv.apply_symm_apply]
  exact congrArg (fun E => E g) (primal_equiv F L d n alpha hn w hw hLang)

def upperParameter (r : Equiv.Perm (Fin n))
    (hr : r*SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n alpha*r⁻¹=
      (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n alpha)⁻¹) : rationalDual F L D false :=
  ⟨SourceLinearFlexibleDualR7.parameter F L d n alpha r,
    SourceLinearFlexibleDualR7.parameter_fixed F L d n alpha r hr⟩

theorem dual_parameter (r : Equiv.Perm (Fin n))
    (hr : r*SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n alpha*r⁻¹=
      (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n alpha)⁻¹) :
    dualEquiv F L D₀ v W hW 1 r (by change (1 : Equiv.Perm (Fin n))*1*1⁻¹=1⁻¹; simp) hr H
      (primal_equation F L d n alpha hn hLang)
      (upperParameter F L d n alpha hn w hw r hr) =
    GeometricSourceStandardDualR8.linearMap F L n hn
      (SourceLinearLangChoiceR6.sourcePoint F L d n alpha hn hLang) := by
  apply Subtype.ext
  change ProjGenLinGroup.mk (MatrixInverseDualConjugacyR8.dualMatrix (Fin n) L 1 r H) *
      ProjGenLinGroup.mk (SourceLinearFlexibleDualR7.dualMatrix F L d n alpha r) *
      (ProjGenLinGroup.mk (MatrixInverseDualConjugacyR8.dualMatrix (Fin n) L 1 r H))⁻¹ =
    ProjGenLinGroup.mk (unitEmbedding (algebraMap F L)
      (SourceLinearLangChoiceR6.sourcePoint F L d n alpha hn hLang))
  rw [←map_inv,←map_mul,←map_mul,SourceLinearLangChoiceR6.sourcePoint_embedding]
  apply congrArg ProjGenLinGroup.mk
  rw [SourceLinearFlexibleDualR7.dualMatrix,BlockReversalMatrixTransportR7.reindex_conjugation]
  simp only [MatrixInverseDualConjugacyR8.dualMatrix,permutationUnit,map_one,one_mul]
  simp only [SourceLinearInverseDualParameterR7.primalMatrix]
  group

end Feit.SourceLinearStandardBlockCoordinatesR8
