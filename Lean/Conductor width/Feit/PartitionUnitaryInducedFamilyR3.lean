import Feit.StandardUnitaryInductionR3
import Feit.PartitionJordanStringsR3
import Feit.OrdinaryVirtualExpansionR2

/-! One actual induced-character family indexed by every partition of n in
the same identity-form GU(Fin n). The source subgroups, inducing characters,
representations and integral multiplicities are all constructed. This file
does not identify the family with a literature GGGR or wavefront family. -/

noncomputable section
namespace Feit.PartitionUnitaryInducedFamilyR3
open PartitionJordanStringsR3 CenteredStandardUnitaryGroupR3
open CenteredJordanSumR2 MatrixWeightTracePairingR2

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2) (n : ℕ)

local instance : Fintype (standardGU F K hquad n) := Fintype.ofFinite _

variable (μ : PartitionOf n)

/-- Literal U1 image attached to the rows of the partition in the common GU. -/
abbrev upperImage :=
  StandardUnitaryInductionR3.upperImage F K hquad (lengths μ.val) n
    (sum_lengths_of_card μ.val μ.property)

/-- Literal U2 image for the same partition and same constructed isometry. -/
abbrev normalImage :=
  StandardUnitaryInductionR3.normalImage F K hquad (lengths μ.val) n
    (sum_lengths_of_card μ.val μ.property)

def ambientEquiv : UnitaryStaircaseInductionR3.GU F K hquad (lengths μ.val) ≃*
    standardGU F K hquad n :=
  StandardUnitaryInductionR3.ambientEquiv F K hquad (lengths μ.val) n
    (sum_lengths_of_card μ.val μ.property)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

abbrev inducingEta : Irr (upperImage F K hquad n μ) :=
  StandardUnitaryInductionR3.inducingEta F K hquad (lengths μ.val) n
    (sum_lengths_of_card μ.val μ.property) p

abbrev inducingTheta : normalImage F K hquad n μ →* ℂˣ :=
  StandardUnitaryInductionR3.inducingTheta F K hquad (lengths μ.val) n
    (sum_lengths_of_card μ.val μ.property) p

/-- The actual finite induced representation. Its carrier is the concrete
space of equivariant functions on the common standard GU. -/
abbrev representation :=
  StandardUnitaryInductionR3.inducedRepresentation F K hquad (lengths μ.val) n
    (sum_lengths_of_card μ.val μ.property) p

def values : standardGU F K hquad n → ℂ :=
  StandardUnitaryInductionR3.induced F K hquad (lengths μ.val) n
    (sum_lengths_of_card μ.val μ.property) p

theorem representation_character : (representation F K hquad n μ p).character =
    values F K hquad n μ p :=
  StandardUnitaryInductionR3.inducedRepresentation_character _ _ _ _ _ _ _

theorem values_eq_induced : values F K hquad n μ p =
    inducedCharacterFunction (upperImage F K hquad n μ) (inducingEta F K hquad n μ p) := rfl

theorem values_normalized (g : standardGU F K hquad n) :
    values F K hquad n μ p g =
      (Nat.card F ^ (Module.finrank K (grade K (weights (lengths μ.val)) 1) / 2) : ℂ)⁻¹ *
        inducedCharacterFunction (normalImage F K hquad n μ)
          (fun u => (inducingTheta F K hquad n μ p u : ℂ)) g :=
  StandardUnitaryInductionR3.induced_normalized _ _ _ _ _ _ _ _

theorem values_transport (g : UnitaryStaircaseInductionR3.GU F K hquad (lengths μ.val)) :
    values F K hquad n μ p (ambientEquiv F K hquad n μ g) =
      inducedCharacterFunction (UnitaryStaircaseInductionR3.guUpper F K hquad (lengths μ.val))
        (UnitaryStaircaseInductionR3.guEta F K hquad (lengths μ.val) p) g :=
  StandardUnitaryInductionR3.induced_transport _ _ _ _ _ _ _ _

theorem inducingEta_degree : (inducingEta F K hquad n μ p).degree =
    Nat.card F ^ (Module.finrank K (grade K (weights (lengths μ.val)) 1) / 2) :=
  StandardUnitaryInductionR3.inducingEta_degree _ _ _ _ _ _ _

theorem inducingEta_field (hrow : 2 ≤ μ.val.rowLen 0) :
    (inducingEta F K hquad n μ p).field = cyclotomicField p :=
  StandardUnitaryInductionR3.inducingEta_field _ _ _ _ _ _ _
    ((nontrivial_string_iff μ.val).mpr hrow)

/-- Every partition produces a genuine ordinary character, expressed in the
same irreducible-character basis of the fixed standard ambient group. -/
def family : VirtualCharacter (standardGU F K hquad n) :=
  OrdinaryVirtualExpansionR2.character (representation F K hquad n μ p)

theorem family_values : VirtualCharacter.character (family F K hquad n μ p) =
    values F K hquad n μ p :=
  (OrdinaryVirtualExpansionR2.character_values _).trans
    (representation_character F K hquad n μ p)

theorem family_coefficient (χ : Irr (standardGU F K hquad n)) :
    family F K hquad n μ p χ = (Module.finrank ℂ
      (Representation.IntertwiningMap χ.realization.representation
        (representation F K hquad n μ p)) : ℤ) :=
  OrdinaryVirtualExpansionR2.coefficient_eq_hom_finrank _ _

theorem family_coefficient_nonnegative (χ : Irr (standardGU F K hquad n)) :
    0 ≤ family F K hquad n μ p χ :=
  OrdinaryVirtualExpansionR2.coefficient_nonnegative _ _

theorem family_coefficient_pairing (χ : Irr (standardGU F K hquad n)) :
    (family F K hquad n μ p χ : ℂ) =
      characterInnerProduct (χ : standardGU F K hquad n → ℂ) (values F K hquad n μ p) := by
  change ((OrdinaryVirtualExpansionR2.character (representation F K hquad n μ p)) χ : ℂ) = _
  rw [OrdinaryVirtualExpansionR2.coefficient_pairing, representation_character]

end Feit.PartitionUnitaryInducedFamilyR3
