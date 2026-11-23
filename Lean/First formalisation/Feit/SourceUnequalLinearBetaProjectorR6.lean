import Feit.SourceUnequalLinearMultiplicityOneR6
import Feit.SourceLinearScalarEtaProjectorR6
import Feit.OrdinaryUnitarySupplementCoordinatesR6
import Feit.SourceUnequalActualAdamsR6
import Feit.SourceUniformAllocationShapesR6

/-! The original unequal full-dual character and its actual shortest-string
beta projector, retaining the full row sums k*((a-i)+(b-i)), original lambda,
psi and (for GU) embedding. The ambient eta multiplicity is derived from
the proved unequal total1 theorem through the actual coordinate square.
The shifted etaH pairing remains unevaluated here. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUnequalLinearBetaProjectorR6
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6 SourcePacketTwoColourR6 SourceUnequalActualAdamsR6
open FiniteMatrixPrimaryOrbitsR3 SourcePacketCriterionR6
open CenteredUnipotentCharacterValuesR2 OrdinaryUnequalSelectorCoordinatesR6
open OrdinaryUnequalLengthsR6 SourceUniformAllocationShapesR6 CenteredJordanSumR2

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
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hbpos : 0<b) (hab : b<a) (hstable : Stable (scalarFrobenius F L) k lam)

theorem ambient_square (g : SourceLinearStaircaseIsotypicR3.Ambient F (lengths k a b)) :
    StandardLinearInductionR3.ambientEquiv F (lengths k a b) (rank k a b)
        (sum_lengths_rank k a b hab.le) (Matrix.SpecialLinearGroup.toGL g) =
      Matrix.SpecialLinearGroup.toGL (linearEquiv F k a b hab g) :=
  (StandardLinearCharacterCoordinatesR3.toGL_specialEquiv F (lengths k a b)
    (rank k a b) (sum_lengths_rank k a b hab.le) g).symm

def originalXi (hab : b<a) (hstable : Stable (scalarFrobenius F L) k lam) :
    Irr ((Matrix (Index (lengths k a b)) (Index (lengths k a b)) F)ˣ) :=
  SourceSingleStringFullGreenR6.linearCharacter h hb hJordan hGL F L (lengths k a b)
    (rank k a b) (rank_pos ha hbpos) (sum_lengths_rank k a b hab.le)
    (SourceUnequalActualAdamsR6.linearLabel F L p ψ k h2kp lam a b ha hbpos hstable)

local notation "rho" => linearRho h hb hJordan hGL F L (rank k a b) (rank_pos ha hbpos) p ψ
  (linearScalarLabel F L p ψ k h2kp lam a b ha hbpos hstable)

include ht hs hdual homega hmon hGLunip hKostka in
theorem original_eta_multiplicity_one :
    characterInnerProduct
      (SourceLinearStaircaseIsotypicR3.eta F (lengths k a b) p :
        SourceLinearStaircaseIsotypicR3.upper F (lengths k a b) → ℂ)
      ((originalXi h hb hJordan hGL F L p ψ k h2kp lam a b ha hbpos hab hstable : _ → ℂ) ∘
        Matrix.SpecialLinearGroup.toGL ∘ (SourceLinearStaircaseIsotypicR3.upper F (lengths k a b)).subtype) = 1 := by
  let E := OrdinarySelectorCoordinateTransportR6.upperEquiv (linearEquiv F k a b hab)
    (SourceLinearStaircaseIsotypicR3.upper F (lengths k a b))
  have he := VirtualFiberProduct.pairing_comp_equiv E
    (linearEta F k a b hab p : linearUpper F k a b hab → ℂ)
    ((rho : _ → ℂ) ∘ Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a b hab).subtype)
  change characterInnerProduct (fun u => linearEta F k a b hab p (E u))
    (fun u => rho (Matrix.SpecialLinearGroup.toGL (E u).val)) = _ at he
  have heta : ∀ u, linearEta F k a b hab p (E u) =
      SourceLinearStaircaseIsotypicR3.eta F (lengths k a b) p u := by
    intro u
    exact OrdinarySelectorCoordinateTransportR6.eta_original (linearEquiv F k a b hab) _ _ u
  have hval : ∀ u, rho (Matrix.SpecialLinearGroup.toGL (E u).val) =
      originalXi h hb hJordan hGL F L p ψ k h2kp lam a b ha hbpos hab hstable
        (Matrix.SpecialLinearGroup.toGL u.val) := by
    intro u
    change rho (Matrix.SpecialLinearGroup.toGL (linearEquiv F k a b hab u.val)) = _
    rw [← ambient_square F k a b hab u.val]
    simp only [originalXi, SourceSingleStringFullGreenR6.linearCharacter,
      VirtualFiberProduct.pullbackIrr_apply, SourcePacketCriterionR6.linearRho,
      SourceUnequalActualAdamsR6.linearLabel]
  simp_rw [heta, hval] at he
  exact he.trans (SourceUnequalLinearMultiplicityOneR6.total_eta_multiplicity_one
    h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka F L p ψ k h2kp lam a b ha hbpos hab hstable)

theorem shortest_length (hab : b<a) : lengths k a b (shortest a ha) = k := by
  exact lengths_last k a b hab

variable (x : Fˣ) (hx : x ^ k = 1) (hxne : x ≠ 1)
  (chi : Irr (Matrix.SpecialLinearGroup (Index (lengths k a b)) F))
  (hchi : characterInnerProduct
    (SourceLinearStaircaseIsotypicR3.eta F (lengths k a b) p :
      SourceLinearStaircaseIsotypicR3.upper F (lengths k a b) → ℂ)
    ((chi : _ → ℂ) ∘ (SourceLinearStaircaseIsotypicR3.upper F (lengths k a b)).subtype) = 1)
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
    (originalXi h hb hJordan hGL F L p ψ k h2kp lam a b ha hbpos hab hstable))

include ht hs hdual homega hmon hGLunip hKostka hAbove in
theorem original_beta_etaH_formula (input : ComplementConjugacyInputR3.PublishedInput) :
    SourceLinearStaircaseIsotypicR3.beta F (lengths k a b) p chi hchi
      (CenteredLinearScalarElementR5.lowerElement F (lengths k a b) (shortest a ha) p x
        (by rw [shortest_length k a b ha hab]; exact hx)) =
      ((CenteredScalarCentralizerHeisenbergR6.etaH F (lengths k a b) (shortest a ha) p x hxne).degree : ℂ) *
        characterInnerProduct
          (CenteredScalarCentralizerHeisenbergR6.etaH F (lengths k a b) (shortest a ha) p x hxne : _ → ℂ)
          (CenteredScalarCentralizerHeisenbergR6.shiftedAmbient F (lengths k a b) (shortest a ha) x
            (originalXi h hb hJordan hGL F L p ψ k h2kp lam a b ha hbpos hab hstable)) := by
  exact SourceLinearScalarEtaProjectorR6.beta_etaH_formula F (lengths k a b) (shortest a ha)
    (by rw [shortest_length k a b ha hab]; exact NeZero.pos k) p x _ hxne chi _ hchi
    (original_eta_multiplicity_one h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka
      F L p ψ k h2kp lam a b ha hbpos hab hstable) hAbove input

end Feit.SourceUnequalLinearBetaProjectorR6
