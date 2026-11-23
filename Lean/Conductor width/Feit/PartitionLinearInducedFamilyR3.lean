import Feit.StandardLinearInductionR3
import Feit.PartitionJordanStringsR3
import Feit.OrdinaryVirtualExpansionR2

/-! One actual induced family for every partition of n in GL(Fin n). The
subgroups and inducing characters are the literal centered-string construction
on the rows, transported by a fixed coordinate equivalence. Every value
function is afforded by a finite induced representation, with actual
nonnegative integral multiplicities. No GGGR or wavefront identification is
asserted; those require the same-data algebraic comparison. -/

noncomputable section
namespace Feit.PartitionLinearInducedFamilyR3
open PartitionJordanStringsR3 StandardLinearInductionR3
open CenteredJordanSumR2 MatrixWeightTracePairingR2

variable (K : Type) [Field K] [Finite K] (n : ℕ)

local instance : Fintype (generalLinear K n) := Fintype.ofFinite _

variable (μ : PartitionOf n)

abbrev upperImage :=
  StandardLinearInductionR3.upperImage K (lengths μ.val) n (sum_lengths_of_card μ.val μ.property)

abbrev normalImage :=
  StandardLinearInductionR3.normalImage K (lengths μ.val) n (sum_lengths_of_card μ.val μ.property)

def ambientEquiv : LinearStaircaseInductionR3.generalLinear K (lengths μ.val) ≃*
    generalLinear K n :=
  StandardLinearInductionR3.ambientEquiv K (lengths μ.val) n (sum_lengths_of_card μ.val μ.property)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

abbrev inducingEta : Irr (upperImage K n μ) :=
  StandardLinearInductionR3.inducingEta K (lengths μ.val) n (sum_lengths_of_card μ.val μ.property) p

abbrev inducingTheta : normalImage K n μ →* ℂˣ :=
  StandardLinearInductionR3.inducingTheta K (lengths μ.val) n (sum_lengths_of_card μ.val μ.property) p

/-- Actual equivariant-function induced representation on the fixed GL(Fin n). -/
abbrev representation :=
  StandardLinearInductionR3.inducedRepresentation K (lengths μ.val) n
    (sum_lengths_of_card μ.val μ.property) p

def values : generalLinear K n → ℂ :=
  StandardLinearInductionR3.induced K (lengths μ.val) n (sum_lengths_of_card μ.val μ.property) p

theorem representation_character : (representation K n μ p).character = values K n μ p :=
  StandardLinearInductionR3.inducedRepresentation_character _ _ _ _ _

theorem values_eq_induced : values K n μ p =
    inducedCharacterFunction (upperImage K n μ) (inducingEta K n μ p) := rfl

theorem values_normalized (g : generalLinear K n) :
    values K n μ p g =
      (Nat.card K ^ (Module.finrank K (grade K (weights (lengths μ.val)) 1) / 2) : ℂ)⁻¹ *
        inducedCharacterFunction (normalImage K n μ)
          (fun u => (inducingTheta K n μ p u : ℂ)) g :=
  StandardLinearInductionR3.induced_normalized _ _ _ _ _ _

theorem values_transport (g : LinearStaircaseInductionR3.generalLinear K (lengths μ.val)) :
    values K n μ p (ambientEquiv K n μ g) =
      inducedCharacterFunction (CenteredUnipotentHeisenbergR2.upper K (lengths μ.val))
        (CenteredUnipotentHeisenbergR2.eta K (lengths μ.val) p) g :=
  StandardLinearInductionR3.induced_transport _ _ _ _ _ _

theorem inducingEta_degree : (inducingEta K n μ p).degree =
    Nat.card K ^ (Module.finrank K (grade K (weights (lengths μ.val)) 1) / 2) :=
  StandardLinearInductionR3.inducingEta_degree _ _ _ _ _

theorem inducingEta_field (hrow : 2 ≤ μ.val.rowLen 0) :
    (inducingEta K n μ p).field = cyclotomicField p :=
  StandardLinearInductionR3.inducingEta_field _ _ _ _ _ ((nontrivial_string_iff μ.val).mpr hrow)

/-- The family in the actual common irreducible-character lattice. -/
def family : VirtualCharacter (generalLinear K n) :=
  OrdinaryVirtualExpansionR2.character (representation K n μ p)

theorem family_values : VirtualCharacter.character (family K n μ p) = values K n μ p :=
  (OrdinaryVirtualExpansionR2.character_values _).trans (representation_character K n μ p)

theorem family_coefficient (χ : Irr (generalLinear K n)) :
    family K n μ p χ = (Module.finrank ℂ
      (Representation.IntertwiningMap χ.realization.representation (representation K n μ p)) : ℤ) :=
  OrdinaryVirtualExpansionR2.coefficient_eq_hom_finrank _ _

theorem family_coefficient_nonnegative (χ : Irr (generalLinear K n)) :
    0 ≤ family K n μ p χ := OrdinaryVirtualExpansionR2.coefficient_nonnegative _ _

theorem family_coefficient_pairing (χ : Irr (generalLinear K n)) :
    (family K n μ p χ : ℂ) =
      characterInnerProduct (χ : generalLinear K n → ℂ) (values K n μ p) := by
  change ((OrdinaryVirtualExpansionR2.character (representation K n μ p)) χ : ℂ) = _
  rw [OrdinaryVirtualExpansionR2.coefficient_pairing, representation_character]

end Feit.PartitionLinearInducedFamilyR3
