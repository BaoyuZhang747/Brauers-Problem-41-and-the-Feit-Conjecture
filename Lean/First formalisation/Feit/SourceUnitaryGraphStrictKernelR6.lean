import Feit.SourceUnitaryGraphProjectiveCorrectionsR6
import Feit.SourceUnitaryGraphSimultaneousR6
import Feit.SpecialLinearStrictPositiveR6

/-! Every literal original-source projective graph correction preserves the
same positive subgroup in both directions, hence the literal determinant-one
triangular strict kernel. The image of that kernel is independent of every
character-derived graph scalar. No radical or rational descent is claimed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUnitaryGraphStrictKernelR6

private theorem inner_corrected_mem_iff
    (I K : Type*) [Fintype I] [DecidableEq I] [Field K]
    (w : I → ℤ) (e : Equiv.Perm I) (hw : ∀i,w (e i)=-w i)
    (r : ℤ) (hr : 0<r) (c : GeneralLinearWeightCentralizerR6.centralizer I w K)
    (x : Matrix.GeneralLinearGroup I K) :
    c.val*GeneralLinearCorrectedGraphR6.corrected I K e x*c.val⁻¹∈
        WeightedUnipotentSubgroupsR2.unitSubgroup K w r hr ↔
      x∈WeightedUnipotentSubgroupsR2.unitSubgroup K w r hr := by
  constructor
  · intro hx
    have hh := CorrectedGraphUnipotentR6.centralizer_conjugates_unipotent I K w r hr
      c⁻¹ _ hx
    have hy : GeneralLinearCorrectedGraphR6.corrected I K e x∈
        WeightedUnipotentSubgroupsR2.unitSubgroup K w r hr := by
      simpa only [Subgroup.coe_inv,inv_inv,mul_assoc,inv_mul_cancel_left,
        mul_inv_cancel_right,inv_mul_cancel,mul_one] using hh
    exact (CorrectedGraphUnipotentR6.corrected_mem I K w e hw r hr x).mp hy
  · exact CorrectedGraphUnipotentR6.inner_corrected_unipotent I K w e hw r hr c x

open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedUnitarySourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryGraphDatumR6 SourceUnitaryGraphGeometryR6 FullProjectiveCentralizerR6
open GeneralLinearCorrectedGraphR6 MatrixPermutationConjugationR3

open FiniteUnitaryEigenKernelProfilesR3 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3

local instance specialFinite (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0<n) (alpha : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n)) (hrho : rho=U.character n hn alpha)
  (chi : Irr (standardSU F K hquad n))
  (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)
  (gGamma : standardGU F K hquad n)
  (hfixGamma : Irr.automorphism
    (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n gGamma*
      StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) chi=chi)


local instance torusFintype : Fintype (FiniteTorusCharacterFourierR3.fixedTorus
    (inverseFrobenius F L) (commonLevel n)) := Fintype.ofFinite _

variable (g : GeneralLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L)
  (hsource : ProjGenLinGroup.mk (g*inverseTranspose (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L (matrix L (inverseFrobenius F L) (commonLevel n) n alpha)*g⁻¹)=
    ProjGenLinGroup.mk (matrix L (inverseFrobenius F L) (commonLevel n) n alpha))

include hsource

theorem preserves_positive_iff (r : ℤ) (hr : 0<r) (x : GeneralLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L) :
    g*inverseTranspose (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L x*g⁻¹∈WeightedUnipotentSubgroupsR2.unitSubgroup L (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) r hr ↔
      x∈WeightedUnipotentSubgroupsR2.unitSubgroup L (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) r hr := by
  have hf := SourceUnitaryGraphProjectiveCorrectionsR6.actual_factor h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma g hsource
  rw [hf.2 x]
  exact inner_corrected_mem_iff (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphPermutation h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
    (weights_reverse h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) r hr
    ⟨_,ScalarLabelAllGraphWeightsR6.fullCentralizer_le L (inverseFrobenius F L)
      (commonLevel n) n alpha (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) hf.1⟩ x

theorem strict_kernel_image_iff (x : GeneralLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L) :
    (∃v:SpecialLinearWeightedTriangularR6.strictKernel (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L,
      SpecialLinearStrictPositiveR6.inclusion (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L v=g*inverseTranspose (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L x*g⁻¹) ↔
    (∃u:SpecialLinearWeightedTriangularR6.strictKernel (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L,
      SpecialLinearStrictPositiveR6.inclusion (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L u=x) := by
  rw [SpecialLinearStrictPositiveR6.exists_preimage_iff,
    SpecialLinearStrictPositiveR6.exists_preimage_iff]
  exact preserves_positive_iff h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma g hsource 1 (by decide) x

theorem preserves_strict_kernel (u:SpecialLinearWeightedTriangularR6.strictKernel (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L) :
    ∃v:SpecialLinearWeightedTriangularR6.strictKernel (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L,
      SpecialLinearStrictPositiveR6.inclusion (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L v=
        g*inverseTranspose (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L (SpecialLinearStrictPositiveR6.inclusion (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L u)*g⁻¹ :=
  (strict_kernel_image_iff h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma g hsource _).mpr ⟨u,rfl⟩

omit hsource in
 theorem strict_kernel_image_independent
    (gGamma2 : standardGU F K hquad n)
    (hfixGamma2 : Irr.automorphism
      (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n gGamma2*
        StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) chi=chi) :
    (SpecialLinearStrictPositiveR6.inclusion (Index L (inverseFrobenius F L) (commonLevel n) n alpha)
      (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) L).range=
    (SpecialLinearStrictPositiveR6.inclusion (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L).range := by
  rw [SpecialLinearStrictPositiveR6.range_eq,SpecialLinearStrictPositiveR6.range_eq]
  exact congrArg (fun v => WeightedUnipotentSubgroupsR2.unitSubgroup L v 1 (by decide))
    (SourceUnitaryGraphSimultaneousR6.weights_independent h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma gGamma2 hfixGamma2)

end Feit.SourceUnitaryGraphStrictKernelR6
