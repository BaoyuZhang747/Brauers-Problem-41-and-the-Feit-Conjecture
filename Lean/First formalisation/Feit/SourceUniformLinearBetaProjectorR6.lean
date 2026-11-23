import Feit.SourceUniformLinearMultiplicityOneR6
import Feit.SourceLinearScalarEtaProjectorR6
import Feit.OrdinaryUniformAmbientCoordinatesR6
import Feit.SourceUniformAllocationShapesR6

/-! The original uniform GL character and its actual shortest-string beta
projector. The ambient eta multiplicity is transported from the proved
canonical total1 theorem, so no manuscript multiplicity premise remains.
This exact projector does not yet evaluate the shifted etaH pairing. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUniformLinearBetaProjectorR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 SourcePacketCriterionR6
open CenteredUnipotentCharacterValuesR2 OrdinaryUniformSelectorCoordinatesR6
open SourceUniformAllocationShapesR6 CenteredJordanSumR2

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGLunip : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hKostka : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (scalarFrobenius F L) k lam)

def originalXi : Irr ((Matrix (Index (uniformLengths k a)) (Index (uniformLengths k a)) F)ˣ) :=
  SourceSingleStringFullGreenR6.linearCharacter h hb hJordan hGL F L (uniformLengths k a)
    (rank k a) (rank_pos ha) (sum_lengths_rank k a)
    (linearDualLabel F L p ψ k hkp lam a ha hstable)

local notation "rho" => linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
  (linearScalarLabel F L p ψ k hkp lam a ha hstable)

include ht hs hdual homega hmon hGLunip hKostka in
theorem original_eta_multiplicity_one :
    characterInnerProduct
      (SourceLinearStaircaseIsotypicR3.eta F (uniformLengths k a) p :
        SourceLinearStaircaseIsotypicR3.upper F (uniformLengths k a) → ℂ)
      ((originalXi h hb hJordan hGL F L p ψ k hkp lam a ha hstable : _ → ℂ) ∘
        Matrix.SpecialLinearGroup.toGL ∘ (SourceLinearStaircaseIsotypicR3.upper F (uniformLengths k a)).subtype) = 1 := by
  let E := OrdinarySelectorCoordinateTransportR6.upperEquiv (linearEquiv F k a)
    (SourceLinearStaircaseIsotypicR3.upper F (uniformLengths k a))
  have he := VirtualFiberProduct.pairing_comp_equiv E
    (linearEta F k a p : linearUpper F k a → ℂ)
    ((rho : _ → ℂ) ∘ Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a).subtype)
  change characterInnerProduct (fun u => linearEta F k a p (E u))
    (fun u => rho (Matrix.SpecialLinearGroup.toGL (E u).val)) = _ at he
  have heta : ∀ u, linearEta F k a p (E u) =
      SourceLinearStaircaseIsotypicR3.eta F (uniformLengths k a) p u := by
    intro u
    exact OrdinarySelectorCoordinateTransportR6.eta_original (linearEquiv F k a) _ _ u
  have hval : ∀ u, rho (Matrix.SpecialLinearGroup.toGL (E u).val) =
      originalXi h hb hJordan hGL F L p ψ k hkp lam a ha hstable
        (Matrix.SpecialLinearGroup.toGL u.val) := by
    intro u
    change rho (Matrix.SpecialLinearGroup.toGL (linearEquiv F k a u.val)) = _
    rw [← OrdinaryUniformAmbientCoordinatesR6.linear_ambient_square F k a u.val]
    simp only [originalXi, SourceSingleStringFullGreenR6.linearCharacter,
      VirtualFiberProduct.pullbackIrr_apply, SourcePacketCriterionR6.linearRho,
      OrdinaryUniformActualLabelsR6.linearDualLabel]
  simp_rw [heta, hval] at he
  exact he.trans (SourceUniformLinearMultiplicityOneR6.total_eta_multiplicity_one
    h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka F L p ψ k hkp lam a ha hstable)

theorem shortest_length : uniformLengths k a (shortest a ha) = k := by
  change k * (a - (a-1)) = k
  rw [show a-(a-1)=1 by omega, mul_one]

variable (x : Fˣ) (hx : x ^ k = 1) (hxne : x ≠ 1)
  (chi : Irr (Matrix.SpecialLinearGroup (Index (uniformLengths k a)) F))
  (hchi : characterInnerProduct
    (SourceLinearStaircaseIsotypicR3.eta F (uniformLengths k a) p :
      SourceLinearStaircaseIsotypicR3.upper F (uniformLengths k a) → ℂ)
    ((chi : _ → ℂ) ∘ (SourceLinearStaircaseIsotypicR3.upper F (uniformLengths k a)).subtype) = 1)
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
    (originalXi h hb hJordan hGL F L p ψ k hkp lam a ha hstable))

include ht hs hdual homega hmon hGLunip hKostka hAbove in
theorem original_beta_etaH_formula (input : ComplementConjugacyInputR3.PublishedInput) :
    SourceLinearStaircaseIsotypicR3.beta F (uniformLengths k a) p chi hchi
      (CenteredLinearScalarElementR5.lowerElement F (uniformLengths k a) (shortest a ha) p x
        (by rw [shortest_length k a ha]; exact hx)) =
      ((CenteredScalarCentralizerHeisenbergR6.etaH F (uniformLengths k a) (shortest a ha) p x hxne).degree : ℂ) *
        characterInnerProduct
          (CenteredScalarCentralizerHeisenbergR6.etaH F (uniformLengths k a) (shortest a ha) p x hxne : _ → ℂ)
          (CenteredScalarCentralizerHeisenbergR6.shiftedAmbient F (uniformLengths k a) (shortest a ha) x
            (originalXi h hb hJordan hGL F L p ψ k hkp lam a ha hstable)) := by
  exact SourceLinearScalarEtaProjectorR6.beta_etaH_formula F (uniformLengths k a) (shortest a ha)
    (by rw [shortest_length k a ha]; exact NeZero.pos k) p x _ hxne chi _ hchi
    (original_eta_multiplicity_one h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka
      F L p ψ k hkp lam a ha hstable) hAbove input

end Feit.SourceUniformLinearBetaProjectorR6
