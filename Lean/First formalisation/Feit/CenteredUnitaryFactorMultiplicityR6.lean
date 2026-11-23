import Feit.CenteredFactorPartitionR6
import Feit.StandardUnitaryStringInductionR3
import Feit.AllPartitionKostkaMultiplicityInputR3
import Feit.GreenFormulaCharactersR3
import Feit.FiniteInductionPairingR3
import Feit.HeisenbergProjectorNormalizationR4

/-! The actual signed-unitary centered factor theta average is transported
through the constructed isometry and row reordering to the old all-partition
family. Its canonical unipotent character coefficient uses only the approved
universal multiplicity input, retaining the precise Ennola sign. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.CenteredUnitaryFactorMultiplicityR6
open CenteredFactorPartitionR6 CenteredUnitaryThetaRadicalR3
open CenteredUnitaryHeisenbergR3 CenteredStandardUnitaryGroupR3
open PartitionJordanStringsR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (hp : ∀ s, 0 < lengths s)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

local instance : Fintype (normal F K hquad lengths) := Fintype.ofFinite _
local instance : Fintype (standardGU F K hquad (∑ s, lengths s)) := Fintype.ofFinite _

theorem family_values (g : standardGU F K hquad (∑ s, lengths s)) :
    PartitionUnitaryInducedFamilyR3.values F K hquad (∑ s, lengths s) (partition lengths hp) p g =
      StandardUnitaryInductionR3.induced F K hquad lengths (∑ s, lengths s) rfl p g :=
  (StandardUnitaryStringInductionR3.induced_eq F K hquad lengths
    (PartitionJordanStringsR3.lengths (shape lengths)) (rowEquiv lengths hp)
    (row_length lengths hp) (∑ s, lengths s) rfl
    (sum_lengths_of_card (shape lengths) (shape_card lengths hp)) p g).symm

theorem family_pairing (ρ : Irr (standardGU F K hquad (∑ s, lengths s))) :
    (PartitionUnitaryInducedFamilyR3.family F K hquad (∑ s, lengths s)
      (partition lengths hp) p ρ : ℂ) =
      characterInnerProduct (eta F K hquad lengths p : _ → ℂ)
        (fun u => ρ (StandardUnitaryInductionR3.inclusion F K hquad lengths (∑ s, lengths s) rfl u)) := by
  rw [PartitionUnitaryInducedFamilyR3.family_coefficient_pairing,
    show PartitionUnitaryInducedFamilyR3.values F K hquad (∑ s, lengths s) (partition lengths hp) p =
      StandardUnitaryInductionR3.induced F K hquad lengths (∑ s, lengths s) rfl p from
        funext (family_values F K hquad lengths hp p), characterInnerProduct_comm,
    StandardUnitaryInductionR3.induced, FiniteInductionPairingR3.induced_irr_irr]
  have he := VirtualFiberProduct.pairing_comp_equiv
    (StandardUnitaryInductionR3.upperEquiv F K hquad lengths (∑ s, lengths s) rfl)
    (StandardUnitaryInductionR3.inducingEta F K hquad lengths (∑ s, lengths s) rfl p)
    (fun u => ρ u.val)
  rw [← he]
  congr 1
  · funext u
    exact StandardUnitaryInductionR3.inducingEta_original F K hquad lengths (∑ s, lengths s) rfl p u

theorem theta_average_family (ρ : Irr (standardGU F K hquad (∑ s, lengths s))) :
    (Nat.card (normal F K hquad lengths) : ℂ)⁻¹ *
      ∑ u : normal F K hquad lengths, (theta F K hquad lengths p u⁻¹ : ℂ) *
        ρ (StandardUnitaryInductionR3.inclusion F K hquad lengths (∑ s, lengths s) rfl u.val) =
      ((eta F K hquad lengths p).degree : ℂ) *
        (PartitionUnitaryInducedFamilyR3.family F K hquad (∑ s, lengths s)
          (partition lengths hp) p ρ : ℂ) := by
  rw [family_pairing]
  exact HeisenbergProjectorNormalizationR4.theta_average_eq_degree_mul_pairing
    (normal F K hquad lengths) (theta F K hquad lengths p) (theta_invariant F K hquad lengths p)
    (commutator_mem_normal F K hquad lengths) (theta_radical F K hquad lengths p)
    (fun u => ρ (StandardUnitaryInductionR3.inclusion F K hquad lengths (∑ s, lengths s) rfl u))

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (hm : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)
  (L : Type) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (e : K →ₐ[F] L) (hn : 0 < ∑ s, lengths s) (lam : PartitionOf (∑ s, lengths s))

include hm in
/-- The actual original theta average equals the exact signed coefficient. -/
theorem theta_average_coefficient :
    (Nat.card (normal F K hquad lengths) : ℂ)⁻¹ *
      ∑ u : normal F K hquad lengths, (theta F K hquad lengths p u⁻¹ : ℂ) *
        GreenFormulaCharactersR3.unitaryCharacter h hb hJordan hGU F K L hquad e
          (∑ s, lengths s) hn lam
          (StandardUnitaryInductionR3.inclusion F K hquad lengths (∑ s, lengths s) rfl u.val) =
      ((eta F K hquad lengths p).degree : ℂ) *
        ((StaircaseSchurCoefficientR3.signedTransposeCoefficient h hb (Nat.card F : ℤ)
          lam (partition lengths hp) : ℤ) : ℂ) := by
  rw [theta_average_family F K hquad lengths hp p]
  rw [hm F K L hquad e p (∑ s, lengths s) hn lam (partition lengths hp)
    (GreenFormulaCharactersR3.unitaryCharacter h hb hJordan hGU F K L hquad e
      (∑ s, lengths s) hn lam) (fun _ => rfl)]

end Feit.CenteredUnitaryFactorMultiplicityR6
