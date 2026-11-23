import Feit.GlobalOrdinaryAbelianDetectorR2
import Feit.SameExtensionTowerFields

/-! From the actual global block-union basic sets at odd primes outside r to
the upper conductor bound and every involution restriction bound for the same
prescribed X. The outside-prime unramifiedness is proved by the global detector,
not supplied as a hypothesis. The two normal levels N <= B remain distinct.
The positive-r statement is stronger than the source's odd squarefree-r case. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Feit.GlobalBrauerResidueConvention

open OrdinaryCharacterAction IntegralFunctionBasis ResidueBrauerCharacter

variable {ℓ : ℕ} [Fact ℓ.Prime] (C : GlobalBrauerResidueConvention ℓ)
  {G H : Type} [Group G] [Finite G] [Group H]

/-- The literal source existence hypothesis: an invariant ordinary basic set
containing rho, for an invariant union of actual blocks in the fixed global
convention. No decomposition coefficient or detector conclusion is included. -/
def HasStableBlockBasicSet (a : H →* MulAut G) (ρ : Irr G) : Prop :=
  ∃ (ℬ : Set (Irr G)) (U : Set (ModularBlocks.Block C.field G)),
    IsStable a ℬ ∧ ρ ∈ ℬ ∧
    (∀ h : H, ∀ b ∈ U, ModularBlocks.mapBlock (a h) b ∈ U) ∧
    IsBasisOfLattice
      (fun i : Selected ℬ => fun n : PrimeRegularElement (G := G) ℓ =>
        selectedCharacter i n.val)
      (fun ψ : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ℓ.Prime)
        (C.primeRegularRootLift G) U => ψ.val.val)

end Feit.GlobalBrauerResidueConvention

namespace Feit.GlobalAbelianTwoSourceFieldsR2

open NumberField OrdinaryCharacterAction

variable {A : Type} [Group A] [Finite A]
  (N B : Subgroup A) [N.Normal] [B.Normal] (hNB : N ≤ B)
  [IsMulCommutative (A ⧸ B)] [IsCyclic (B ⧸ N.subgroupOf B)]
  (ρ : Irr N)
  (α : CharacterExtensions (N.subgroupOf B)
    (CharacterExtensions.normalCharacter N ρ B hNB))
  (X : CharacterExtensions B α.val) (H : Subgroup A)

include hNB in
/-- The original upper character has conductor dividing 4|A/B|r, and each
restriction of that same X to N joined with an involution lies in Q(zeta_8r).
One fixed global convention is used at each prime. Its single actual basic-set
hypothesis supplies the needed unramifiedness through the proved detector. -/
theorem field_conductor_and_involution_bounds
    (hQ : IsPGroup 2 (A ⧸ B)) (hHtwo : IsPGroup 2 H)
    (hH : Function.Surjective ((QuotientGroup.mk' B).comp H.subtype))
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hI : ∀ t : A, BrauerRealisationInput (N ⊔ Subgroup.zpowers t : Subgroup A))
    (hrational : α.val.field = ⊥)
    (hinv : ∀ g : A, ∀ n : N, ρ (MulAut.conjNormal g n) = ρ n)
    (C : ∀ ℓ : ℕ, ℓ.Prime → GlobalBrauerResidueConvention ℓ)
    (hSerre : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime),
      letI : Fact ℓ.Prime := ⟨hℓ⟩
      (C ℓ hℓ).SerreLatticeIndependenceInput)
    (hNavarro : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime),
      letI : Fact ℓ.Prime := ⟨hℓ⟩
      (C ℓ hℓ).NavarroStableTraceInput N)
    {r : ℕ} (hr : 0 < r)
    (hbasic : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ℓ ≠ 2 → ¬ ℓ ∣ r →
      letI : Fact ℓ.Prime := ⟨hℓ⟩
      (C ℓ hℓ).HasStableBlockBasicSet
        ((MulAut.conjNormal : A →* MulAut N).comp H.subtype) ρ) :
    X.val.field ≤ cyclotomicField (4 * Nat.card (A ⧸ B) * r) ∧
      X.val.conductor ∣ 4 * Nat.card (A ⧸ B) * r ∧
      ∀ t : A, t ^ 2 = 1 →
        (CharacterExtensions.restriction N ρ (N ⊔ Subgroup.zpowers t) le_sup_left
          (CharacterExtensions.towerExtension N ρ B hNB α X)).val.field ≤
            cyclotomicField (8 * r) := by
  have hαρ : ∀ n : N, α.val ⟨n.val, hNB n.property⟩ = ρ n := by
    intro n
    have ha := α.property (⟨⟨n.val, hNB n.property⟩, n.property⟩ : N.subgroupOf B)
    rw [CharacterExtensions.normalCharacter_apply] at ha
    exact ha
  have he : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ¬ ℓ ∣ r →
      (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1 := by
    intro ℓ hℓ hℓtwo hℓr
    let : Fact ℓ.Prime := ⟨hℓ⟩
    obtain ⟨ℬ, U, hℬ, hρ, hU, hbase⟩ := hbasic ℓ hℓ hℓtwo hℓr
    exact GlobalOrdinaryAbelianDetectorR2.characterField_unramified
      N B hNB α.val X H ℓ (C ℓ hℓ) hQ hHtwo hA hN
      (hSerre ℓ hℓ) (hNavarro ℓ hℓ) hrational hℓtwo hH
      ℬ hℬ ρ hρ hinv hαρ U hU hbase
  have hupper := AbelianTwoExtensionConductor.field_and_conductor
    B α.val X hrational hA hQ hr he
  have hboth := CharacterExtensions.simultaneous_tower_fields
    N ρ B hNB α X hrational hA hQ hI hr he
  exact ⟨hupper.1, hupper.2, hboth.2⟩

end Feit.GlobalAbelianTwoSourceFieldsR2
