import Feit.SourceLinearDatumCorrectionR6
import Feit.OrdinaryLinearSelectedSupplementR6

/-! Full automorphism-stabilizer supplements for the actual selected
constituent of each original GL source family, in literal centered coordinates.
The source constituent counts and graded determinant indices discharge the
generic count premise. All actual standard generators have proved ambient
lifts and pair transport, including arbitrary-length graph transport.
The original total eta multiplicity-one assertion remains OPEN, and the
fixed-pair constituent/eta occurrence is explicit. Full generation retains
only the existing approved quotient-generation input and actual perfectness
and simple-quotient hypotheses. This does not complete a matched pair. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceLinearSelectedSupplementR6
open CenteredJordanSumR2 CenteredUnipotentCharacterValuesR2
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open NilpotentJordanBasisInputR3 OrdinaryUniformRootCosetR6
open FiniteMatrixPrimaryOrbitsR3
open SelectorStabilizerGeometryR2 SelectorAutomorphismGeometryR2

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})
  (hGL : LinearCharacterFormulaInput h hbasis hJordan)
  (hsep : LinearFormulaInjectivityInput h hbasis hJordan)
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

section Uniform
open OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open OrdinaryUniformSelectorCoordinatesR6
variable (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (scalarFrobenius F L) k lam)
  (hn : 3 ≤ rank k a)

local notation "len" => uniformLengths k a
local notation "E" => StandardLinearInductionR3.ambientEquiv F len (rank k a) (sum_lengths_rank k a)
local notation "rho0" => FullGreenFormulaCharactersR4.linearCharacter h hbasis hJordan hGL F L
  (rank k a) (rank_pos ha) (linearDualLabel F L p psi k hkp lam a ha hstable)
local notation "rho" => VirtualFiberProduct.pullbackIrr E rho0
local notation "GL" => (Matrix (Index len) (Index len) F)ˣ
local notation "SL" => Matrix.SpecialLinearGroup (Index len) F
local notation "j" => (Matrix.SpecialLinearGroup.toGL : SL →* GL)
local notation "U" => SourceLinearStaircaseIsotypicR3.upper F len
local notation "eta" => SourceLinearStaircaseIsotypicR3.eta F len p

variable [Group.IsPerfect (Matrix.SpecialLinearGroup (Index (uniformLengths k a)) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F
    (Index (uniformLengths k a)))]

include hsep hKL hn in
theorem uniform_full_innerProduct (theta : Irr SL)
    (htotal : characterInnerProduct (eta : U → ℂ)
      ((rho : GL → ℂ) ∘ j ∘ (U).subtype) = 1)
    (htheta : Irr.LiesAbove j theta rho) (heta : Irr.LiesAbove (U).subtype eta theta) :
    InnerProduct (automorphisms theta) (lowerAutomorphisms theta U eta) := by
  let : Nonempty (Index len) := ⟨(StandardLinearInductionR3.indexEquiv len
    (rank k a) (sum_lengths_rank k a)).symm ⟨0, rank_pos ha⟩⟩
  have hdim : 3 ≤ Fintype.card (Index len) := by
    rw [Fintype.card_congr (StandardLinearInductionR3.indexEquiv len (rank k a)
      (sum_lengths_rank k a)), Fintype.card_fin]
    exact hn
  have hc := SourceLinearDatumCorrectionR6.uniform_constituents_card
    h hbasis hJordan hGL hsep F L p psi k hkp lam a ha hstable
  have hi := OrdinarySourceGradedImagesR6.linear_uniform_index F k a (NeZero.pos k) ha
  exact OrdinaryLinearSelectedSupplementR6.full_innerProduct F len p rho theta
    htotal htheta heta (hc.trans hi.symm) hKL hdim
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
local notation "U" => SourceLinearStaircaseIsotypicR3.upper F len
local notation "eta" => SourceLinearStaircaseIsotypicR3.eta F len p

variable [Group.IsPerfect (Matrix.SpecialLinearGroup (Index (lengths k a b)) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F
    (Index (lengths k a b)))]

include hsep hKL in
theorem unequal_full_innerProduct (theta : Irr SL)
    (htotal : characterInnerProduct (eta : U → ℂ)
      ((rho : GL → ℂ) ∘ j ∘ (U).subtype) = 1)
    (htheta : Irr.LiesAbove j theta rho) (heta : Irr.LiesAbove (U).subtype eta theta) :
    InnerProduct (automorphisms theta) (lowerAutomorphisms theta U eta) := by
  have hlen : 3 ≤ len ⟨0, ha⟩ := by
    simp only [lengths, Nat.sub_zero]
    have hk := NeZero.pos k
    have ha2 : 2 ≤ a := by omega
    nlinarith
  let coord : Fin 3 → Index len := fun i => ⟨⟨0, ha⟩, ⟨i.val, lt_of_lt_of_le i.isLt hlen⟩⟩
  have hcoord : Function.Injective coord := by
    intro i other he
    exact Fin.ext (congrArg (fun x : Index len => x.2.val) he)
  let : Nonempty (Index len) := ⟨coord 0⟩
  have hdim : 3 ≤ Fintype.card (Index len) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective coord hcoord
  have hc := SourceLinearDatumCorrectionR6.unequal_constituents_card
    h hbasis hJordan hGL hsep F L p psi k h2kp lam a b ha hb hab hstable
  have hi := OrdinarySourceGradedImagesR6.linear_unequal_index F k a b (NeZero.pos k) hab
  exact OrdinaryLinearSelectedSupplementR6.full_innerProduct F len p rho theta
    htotal htheta heta (hc.trans hi.symm) hKL hdim
end Unequal

end Feit.SourceLinearSelectedSupplementR6
