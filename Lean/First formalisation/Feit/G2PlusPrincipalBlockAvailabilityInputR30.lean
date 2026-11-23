import Feit.G2OriginalScalarInertiaR28
import Feit.G2PlusEvenFixedSubgroupR30
import Feit.DudasMallePrincipalExtensionInputR30
import Mathlib.Data.ZMod.Basic

/-! The original G2[1] principal-block source boundary. Brauer's splitting
field theorem (Serre, Theorem 24), Navarro's principal block/idempotent and
reduction dictionary (3.1, 3.3, 3.11), and the given membership list in
Dudas (2018), Exercise 5.7, supply these data for the authentic original
G2 character. The exponent condition supplies a splitting field for both
the intermediate group and its normal subgroup. No extension is supplied. -/
noncomputable section
set_option Elab.async false
namespace Feit.G2PlusPrincipalBlockAvailabilityInputR30
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient CharacterExtensions
open G2PlusEvenFixedSubgroupR30 DudasMallePrincipalExtensionInputR30

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Finite (fixed sigma (2 * f))] (chi : Irr (fixed sigma (2 * f)))

local notation "phi" => automorphism sigma (2 * f) hr

/-- Genuine principal idempotents and support of the SAME original character,
uniform over actual fixed residue conventions and sufficient cyclotomic fields. -/
def Input : Prop :=
  ∀ (b ell m : ℕ) [Fact ell.Prime] [NumberField (cyclotomicField m)]
    (C : GlobalBrauerResidueConvention ell),
    0 < m → Monoid.exponent (preimage phi b) ∣ m →
    7 ≤ ell → orderOf ((3 ^ f : ℕ) : ZMod ell) = 3 →
    ∃ bN : ModularBlocks.Block C.field (normalInPreimage phi b),
      ∃ bB : ModularBlocks.Block C.field (preimage phi b),
        PrincipalAt C (cyclotomicField m) bN ∧
        PrincipalAt C (cyclotomicField m) bB ∧
        C.OrdinarySupportedAt (cyclotomicField m) bN
          (CharacterExtensions.normalCharacter (normal phi) (CyclicAutomorphismAmbient.normalCharacter phi chi)
            (preimage phi b) (le_quotientPreimage (normal phi) (outerSubgroup phi b)))

#check Input

end Feit.G2PlusPrincipalBlockAvailabilityInputR30
