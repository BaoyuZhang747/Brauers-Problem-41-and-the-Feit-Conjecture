import Feit.CenteredFactorPartitionR6
import Feit.StandardLinearStringInductionR3
import Feit.AllPartitionKostkaMultiplicityInputR3
import Feit.GreenFormulaCharactersR3
import Feit.FiniteInductionPairingR3
import Feit.HeisenbergProjectorNormalizationR4

/-! The literal centered factor theta average is transported to the existing
all-partition induced family. For the fixed canonical unipotent Green
character, the approved universal comparison then evaluates this actual
average as its degree factor times the literal Schur--HL coefficient.
No semisimple multiplicity or one-letter functional comparison is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.CenteredLinearFactorMultiplicityR6
open CenteredFactorPartitionR6 CenteredUnipotentHeisenbergR2
open PartitionJordanStringsR3

variable (F : Type) [Field F] [Finite F]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (hp : ∀ s, 0 < lengths s)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

local instance : Fintype (normal F lengths) := Fintype.ofFinite _
local instance : Fintype (StandardLinearInductionR3.generalLinear F (∑ s, lengths s)) :=
  Fintype.ofFinite _

theorem family_values (g : StandardLinearInductionR3.generalLinear F (∑ s, lengths s)) :
    PartitionLinearInducedFamilyR3.values F (∑ s, lengths s) (partition lengths hp) p g =
      StandardLinearInductionR3.induced F lengths (∑ s, lengths s) rfl p g :=
  (StandardLinearStringInductionR3.induced_eq F lengths
    (PartitionJordanStringsR3.lengths (shape lengths)) (rowEquiv lengths hp)
    (row_length lengths hp) (∑ s, lengths s) rfl
    (sum_lengths_of_card (shape lengths) (shape_card lengths hp)) p g).symm

theorem family_pairing (ρ : Irr (StandardLinearInductionR3.generalLinear F (∑ s, lengths s))) :
    (PartitionLinearInducedFamilyR3.family F (∑ s, lengths s) (partition lengths hp) p ρ : ℂ) =
      characterInnerProduct (eta F lengths p : _ → ℂ)
        (fun u => ρ (StandardLinearInductionR3.inclusion F lengths (∑ s, lengths s) rfl u)) := by
  rw [PartitionLinearInducedFamilyR3.family_coefficient_pairing,
    show PartitionLinearInducedFamilyR3.values F (∑ s, lengths s) (partition lengths hp) p =
      StandardLinearInductionR3.induced F lengths (∑ s, lengths s) rfl p from
        funext (family_values F lengths hp p), characterInnerProduct_comm,
    StandardLinearInductionR3.induced, FiniteInductionPairingR3.induced_irr_irr]
  have he := VirtualFiberProduct.pairing_comp_equiv
    (StandardLinearInductionR3.upperEquiv F lengths (∑ s, lengths s) rfl)
    (StandardLinearInductionR3.inducingEta F lengths (∑ s, lengths s) rfl p)
    (fun u => ρ u.val)
  rw [← he]
  congr 1
  · funext u
    exact StandardLinearInductionR3.inducingEta_original F lengths (∑ s, lengths s) rfl p u

theorem theta_average_family
    (ρ : Irr (StandardLinearInductionR3.generalLinear F (∑ s, lengths s))) :
    (Nat.card (normal F lengths) : ℂ)⁻¹ *
      ∑ u : normal F lengths, (theta F lengths p u⁻¹ : ℂ) *
        ρ (StandardLinearInductionR3.inclusion F lengths (∑ s, lengths s) rfl u.val) =
      ((eta F lengths p).degree : ℂ) *
        (PartitionLinearInducedFamilyR3.family F (∑ s, lengths s) (partition lengths hp) p ρ : ℂ) := by
  rw [family_pairing]
  exact HeisenbergProjectorNormalizationR4.theta_average_eq_degree_mul_pairing
    (normal F lengths) (theta F lengths p) (theta_invariant F lengths p)
    (commutator_mem_normal F lengths) (theta_radical F lengths p)
    (fun u => ρ (StandardLinearInductionR3.inclusion F lengths (∑ s, lengths s) rfl u))

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hm : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)
  (L : Type) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hn : 0 < ∑ s, lengths s) (lam : PartitionOf (∑ s, lengths s))

include hm in
/-- Actual factor average with no supplied character-value or pairing equality. -/
theorem theta_average_coefficient :
    (Nat.card (normal F lengths) : ℂ)⁻¹ *
      ∑ u : normal F lengths, (theta F lengths p u⁻¹ : ℂ) *
        GreenFormulaCharactersR3.linearCharacter h hb hJordan hGL F L
          (∑ s, lengths s) hn lam
          (StandardLinearInductionR3.inclusion F lengths (∑ s, lengths s) rfl u.val) =
      ((eta F lengths p).degree : ℂ) *
        ((HallLittlewoodSchurTriangularityR3.evaluatedCoefficient h hb (Nat.card F : ℤ)
          ((PartitionShapeEquivalenceR3.partitionEquiv (∑ s, lengths s)).symm
            (PartitionShapeEquivalenceR3.partitionTranspose lam))
          ((PartitionShapeEquivalenceR3.partitionEquiv (∑ s, lengths s)).symm
            (partition lengths hp)) : ℤ) : ℂ) := by
  rw [theta_average_family F lengths hp p]
  rw [hm F L p (∑ s, lengths s) hn lam (partition lengths hp)
    (GreenFormulaCharactersR3.linearCharacter h hb hJordan hGL F L (∑ s, lengths s) hn lam)
    (fun _ => rfl)]

end Feit.CenteredLinearFactorMultiplicityR6
