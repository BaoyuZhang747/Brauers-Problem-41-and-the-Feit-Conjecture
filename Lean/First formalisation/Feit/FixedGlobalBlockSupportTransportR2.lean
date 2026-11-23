import Feit.FixedGlobalOrdinaryBlockSupportR2
import Feit.ModularBlockSupportTransportR2
import Feit.FixedGlobalBrauerTransportR2

/-! Fixed-convention block support under actual coefficient inflation and
equality of prime-regular ordinary values. The latter is derived from genuine
Brauer independence and the already explicit stable-reduction trace input.
There is no new common-block, partition or source-specific published input.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.GlobalBrauerResidueConvention
open NumberField NumberFieldModularSystem FixedGlobalResidueLocalSystem
open ModularBlocks SimpleRepresentationClasses

variable {p : ℕ} [Fact p.Prime] (C : GlobalBrauerResidueConvention p)
  (F : IntermediateField ℚ ℂ) [NumberField F]
  {G H : Type} [Group G] [Finite G] [Group H] [Finite H]

/-- The same actual coefficient model inflated through a homomorphism has
support in the corresponding genuine block. -/
theorem modelSupported_comp_iff (hSerre : C.SerreLatticeIndependenceInput)
    (f : G →* H) (b : Block C.field G) (B : Block C.field H)
    (hmap : QuotientInflationR2.groupAlgebraMap f b.val = B.val)
    {d : ℕ} (ρ : Representation F H (Fin d → F)) :
    ModelSupported C F b (ρ.comp f) ↔ ModelSupported C F B ρ := by
  let := prime_liesOver F C.reduction p
  let := residueAlgebra F C.reduction
  exact coefficientSupported_comp_iff
    (systemOfLiesOver F (prime F C.reduction) (Fact.out : p.Prime))
    (hSerre F) f b B hmap ρ

/-- Equal prime-regular complex traces give equal genuine block support.
The common cyclotomic field constructs the required residue-root inverse. -/
theorem modelSupported_iff_of_regular_character_eq
    (htrace : C.NavarroStableTraceInput G)
    {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ F]
    (hcard : Nat.card G ∣ m) (b : Block C.field G)
    {d e : ℕ} (ρ : Representation F G (Fin d → F))
    (τ : Representation F G (Fin e → F))
    (h : ∀ g, IsPrimeRegular p g → (ρ.character g : ℂ) = (τ.character g : ℂ)) :
    ModelSupported C F b ρ ↔ ModelSupported C F b τ := by
  let P := prime F C.reduction
  let := prime_liesOver F C.reduction p
  let := localAlgebra F C.reduction
  let := residueAlgebra F C.reduction
  let := residueTower F C.reduction
  let : CharP (residueField F P) p :=
    characteristic_of_liesOver F P (Fact.out : p.Prime)
  let r := FixedGlobalBrauerTransportR2.localPrimeRegularRootLift
    F C.reduction (Fact.out : p.Prime) G hcard
  let L := stableIntegralLattice (localRing F P) ρ
  let M := stableIntegralLattice (localRing F P) τ
  have ht := htrace F r
  have he : ResidueBrauerCharacter.character (K := F) r
      (L.splittingReduction (residueField F P) C.field) =
      ResidueBrauerCharacter.character (K := F) r
        (M.splittingReduction (residueField F P) C.field) := by
    rw [ht (Fin d → F) ρ L, ht (Fin e → F) τ M]
    funext g
    exact Subtype.coe_injective (h g.val g.property)
  exact jhSupported_iff_of_brauer_character_eq (Fact.out : p.Prime) r
    (IsFractionRing.injective (localRing F P) F) b
    (L.splittingReduction (residueField F P) C.field)
    (M.splittingReduction (residueField F P) C.field) he

/-- Same-F ordinary block support depends only on prime-regular values,
once actual models are supplied. All composition-count equality is proved. -/
theorem ordinarySupportedAt_iff_of_regular_values
    (hSerre : C.SerreLatticeIndependenceInput) (htrace : C.NavarroStableTraceInput G)
    {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ F]
    (hcard : Nat.card G ∣ m) (b : Block C.field G) (χ ψ : Irr G)
    {d e : ℕ} (ρ : Representation F G (Fin d → F))
    (τ : Representation F G (Fin e → F))
    (hρ : ∀ g, (ρ.character g : ℂ) = χ g)
    (hτ : ∀ g, (τ.character g : ℂ) = ψ g)
    (h : ∀ g, IsPrimeRegular p g → χ g = ψ g) :
    OrdinarySupportedAt C F b χ ↔ OrdinarySupportedAt C F b ψ := by
  rw [ordinarySupportedAt_iff_model C F hSerre b χ ρ hρ,
    ordinarySupportedAt_iff_model C F hSerre b ψ τ hτ]
  exact modelSupported_iff_of_regular_character_eq C F htrace hcard b ρ τ
    (fun g hg => (hρ g).trans ((h g hg).trans (hτ g).symm))

end Feit.GlobalBrauerResidueConvention
