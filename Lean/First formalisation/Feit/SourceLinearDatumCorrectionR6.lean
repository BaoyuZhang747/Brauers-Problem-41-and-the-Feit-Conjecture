import Feit.OrdinaryInertiaKernelCorrectionR6
import Feit.OrdinaryConstituentCountTransportR6
import Feit.OrdinaryLinearDatumInertiaR6
import Feit.OrdinarySourceGradedImagesR6
import Feit.OrdinaryUniformSelectorCoordinatesR6
import Feit.OrdinaryUnequalSelectorCoordinatesR6
import Feit.FiniteSourceUniformCountR6
import Feit.SourceUnequalRestrictionCountR6

/-! Actual GL inertia correction for the two original source families.
The canonical full-Green character is pulled back through the literal matrix
reindexing to the centered source datum. Its constituent count is transported
through the proved SL/GL square and evaluated by the existing source count.
The actual graded stabilizer has the same determinant-image index, so every
inertia element is an actual SL element times an actual datum stabilizer.

Only the fixed-pair constituent and its eta occurrence are selected here.
The source total eta multiplicity-one assertion remains explicitly OPEN.
No constituent count, image equality, stabilizer inclusion or correction is
supplied as a family hypothesis. These are the ambient correction steps at
uniform_staircases.tex 139 and unequal_staircases.tex 211--212, not the field
or graph automorphism transport or the full automorphism supplement. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceLinearDatumCorrectionR6
open CenteredJordanSumR2 CenteredUnipotentCharacterValuesR2
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open NilpotentJordanBasisInputR3 OrdinaryUniformRootCosetR6
open FiniteMatrixPrimaryOrbitsR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})
  (hGL : LinearCharacterFormulaInput h hbasis hJordan)
  (hsep : LinearFormulaInjectivityInput h hbasis hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

section Uniform
open OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open OrdinaryUniformSelectorCoordinatesR6
variable (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (scalarFrobenius F L) k lam)

local notation "len" => uniformLengths k a
local notation "E" => StandardLinearInductionR3.ambientEquiv F len (rank k a) (sum_lengths_rank k a)
local notation "rho0" => FullGreenFormulaCharactersR4.linearCharacter h hbasis hJordan hGL F L
  (rank k a) (rank_pos ha) (linearDualLabel F L p psi k hkp lam a ha hstable)
local notation "rho" => VirtualFiberProduct.pullbackIrr E rho0
local notation "GL" => (Matrix (Index len) (Index len) F)ˣ
local notation "SL" => Matrix.SpecialLinearGroup (Index len) F
local notation "j" => (Matrix.SpecialLinearGroup.toGL : SL →* GL)

include hsep in
theorem uniform_constituents_card :
    Nat.card {theta : Irr SL // Irr.LiesAbove j theta rho} =
      Nat.gcd k (Nat.card F - 1) := by
  exact (OrdinaryConstituentCountTransportR6.constituents_card_of_square
    (linearEquiv F k a) E j Matrix.SpecialLinearGroup.toGL
    (fun x => (StandardLinearCharacterCoordinatesR3.toGL_specialEquiv F len
      (rank k a) (sum_lengths_rank k a) x).symm) rho0).trans
    (FiniteSourceUniformCountR6.linear_constituents_card
      h hbasis hJordan hGL hsep F L p psi k hkp lam a ha hstable)

variable [Algebra (ZMod p) F]

include hsep in
theorem uniform_exists_special_mul (theta : Irr SL)
    (htotal : characterInnerProduct (SourceLinearStaircaseIsotypicR3.eta F len p :
      SourceLinearStaircaseIsotypicR3.upper F len → ℂ)
      ((rho : GL → ℂ) ∘ j ∘ (SourceLinearStaircaseIsotypicR3.upper F len).subtype) = 1)
    (htheta : Irr.LiesAbove j theta rho)
    (heta : Irr.LiesAbove (SourceLinearStaircaseIsotypicR3.upper F len).subtype
      (SourceLinearStaircaseIsotypicR3.eta F len p) theta)
    (g : GL) (hg : g ∈ LinearDeterminantRestrictionR4.inertia F (Index len) theta) :
    ∃ (n : SL) (s : CenteredLinearPairStabilizerR3.stabilizer F len),
      g = j n * (s : GL) := by
  let : Nonempty (Index len) := ⟨(StandardLinearInductionR3.indexEquiv len
    (rank k a) (sum_lengths_rank k a)).symm ⟨0, rank_pos ha⟩⟩
  have hc := uniform_constituents_card h hbasis hJordan hGL hsep F L p psi
    k hkp lam a ha hstable
  have hi := OrdinarySourceGradedImagesR6.linear_uniform_index F k a (NeZero.pos k) ha
  obtain ⟨n, s, hns⟩ := OrdinaryInertiaKernelCorrectionR6.exists_kernel_mul_of_constituent_count
    Matrix.GeneralLinearGroup.det j Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker F (Index len))
    Matrix.GeneralLinearGroup.det_surjective rho theta htheta
    (CenteredLinearPairStabilizerR3.stabilizer F len)
    (OrdinaryLinearDatumInertiaR6.datum_stabilizer_le_inertia F len p rho theta
      htotal htheta heta) (hc.trans hi.symm) g hg
  have hn : (n : GL) ∈ (j).range := by
    change (n : GL) ∈ GeneralLinearDeterminantQuotientR3.specialImage F (Index len)
    rw [← GeneralLinearDeterminantQuotientR3.determinant_ker F (Index len)]
    exact n.property
  obtain ⟨n0, hn0⟩ := hn
  exact ⟨n0, s, by rw [hn0]; exact hns⟩
end Uniform

section Unequal
open FiniteSourceTwoColourTorusR6 OrdinaryUnequalLengthsR6
open SourcePacketCriterionR6 SourcePacketTwoColourR6
variable (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : b < a)
  (hstable : Stable (scalarFrobenius F L) k lam)

local notation "len" => lengths k a b
local notation "E" => StandardLinearInductionR3.ambientEquiv F len (rank k a b)
  (sum_lengths_rank k a b hab.le)
local notation "rho0" => linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb)
  p psi (linearScalarLabel F L p psi k h2kp lam a b ha hb hstable)
local notation "rho" => VirtualFiberProduct.pullbackIrr E rho0
local notation "GL" => (Matrix (Index len) (Index len) F)ˣ
local notation "SL" => Matrix.SpecialLinearGroup (Index len) F
local notation "j" => (Matrix.SpecialLinearGroup.toGL : SL →* GL)

include hsep in
theorem unequal_constituents_card :
    Nat.card {theta : Irr SL // Irr.LiesAbove j theta rho} =
      Nat.gcd k (Nat.card F - 1) := by
  exact (OrdinaryConstituentCountTransportR6.constituents_card_of_square
    (OrdinaryUnequalSelectorCoordinatesR6.linearEquiv F k a b hab) E j
    Matrix.SpecialLinearGroup.toGL
    (fun x => (StandardLinearCharacterCoordinatesR3.toGL_specialEquiv F len
      (rank k a b) (sum_lengths_rank k a b hab.le) x).symm) rho0).trans
    (SourceUnequalRestrictionCountR6.linear_restriction_card_and_multiplicity
      h hbasis hJordan hGL hsep F L p psi k h2kp lam a b ha hb hab.ne' hstable).1

variable [Algebra (ZMod p) F]

include hsep in
theorem unequal_exists_special_mul (theta : Irr SL)
    (htotal : characterInnerProduct (SourceLinearStaircaseIsotypicR3.eta F len p :
      SourceLinearStaircaseIsotypicR3.upper F len → ℂ)
      ((rho : GL → ℂ) ∘ j ∘ (SourceLinearStaircaseIsotypicR3.upper F len).subtype) = 1)
    (htheta : Irr.LiesAbove j theta rho)
    (heta : Irr.LiesAbove (SourceLinearStaircaseIsotypicR3.upper F len).subtype
      (SourceLinearStaircaseIsotypicR3.eta F len p) theta)
    (g : GL) (hg : g ∈ LinearDeterminantRestrictionR4.inertia F (Index len) theta) :
    ∃ (n : SL) (s : CenteredLinearPairStabilizerR3.stabilizer F len),
      g = j n * (s : GL) := by
  let : Nonempty (Index len) := ⟨(StandardLinearInductionR3.indexEquiv len
    (rank k a b) (sum_lengths_rank k a b hab.le)).symm ⟨0, rank_pos ha hb⟩⟩
  have hc := unequal_constituents_card h hbasis hJordan hGL hsep F L p psi
    k h2kp lam a b ha hb hab hstable
  have hi := OrdinarySourceGradedImagesR6.linear_unequal_index F k a b (NeZero.pos k) hab
  obtain ⟨n, s, hns⟩ := OrdinaryInertiaKernelCorrectionR6.exists_kernel_mul_of_constituent_count
    Matrix.GeneralLinearGroup.det j Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker F (Index len))
    Matrix.GeneralLinearGroup.det_surjective rho theta htheta
    (CenteredLinearPairStabilizerR3.stabilizer F len)
    (OrdinaryLinearDatumInertiaR6.datum_stabilizer_le_inertia F len p rho theta
      htotal htheta heta) (hc.trans hi.symm) g hg
  have hn : (n : GL) ∈ (j).range := by
    change (n : GL) ∈ GeneralLinearDeterminantQuotientR3.specialImage F (Index len)
    rw [← GeneralLinearDeterminantQuotientR3.determinant_ker F (Index len)]
    exact n.property
  obtain ⟨n0, hn0⟩ := hn
  exact ⟨n0, s, by rw [hn0]; exact hns⟩
end Unequal

end Feit.SourceLinearDatumCorrectionR6
