import Feit.CyclicNormExtensionReturns
import Feit.TwoPrimeGroupImage

/-!
# The actual coefficient-return homomorphism

On a subgroup fixing the base character field and all quotient-order
roots of unity, the already constructed extension return cocycle becomes
an actual homomorphism. For a cyclic quotient of order 2^a 3^b a nontrivial
image therefore supplies an actual return line of order two or three.
This is the group/line step of `two_prime_extensions.tex`, lines 78--101;
modular Clifford freeness and decomposition-number arguments are separate.
-/

noncomputable section
namespace Feit.ExtensionReturnHom

/-- Fixing the actual roots fixes every actual quotient line. -/
theorem coefficient_eq_self_of_roots_fixed {E : Type*} [Group E] [Finite E]
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : ∀ z : cyclotomicClosure, z ^ Nat.card E = 1 → σ z = z)
    (ℓ : E →* ℂˣ) : LinearCharacterGalois.coefficient σ ℓ = ℓ := by
  apply MonoidHom.ext
  intro x
  apply Units.ext
  rw [LinearCharacterGalois.coefficient_coe]
  have hx : (LinearCharacterGalois.closure ℓ x : cyclotomicClosure) ^ Nat.card E = 1 := by
    have hp := congrArg (fun z : cyclotomicClosureˣ => (z : cyclotomicClosure))
      (map_pow (LinearCharacterGalois.closure ℓ) x (Nat.card E))
    simpa only [pow_card_eq_one', map_one, Units.val_one, Units.val_pow_eq_pow_val] using hp.symm
  rw [hσ _ hx, LinearCharacterGalois.closure_coe]

/-- The source's assertion that the cyclotomic field is fixed supplies
the literal root-fixing hypothesis. -/
theorem roots_fixed_of_cyclotomic_fixed {m : ℕ}
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure (cyclotomicField m) σ) :
    ∀ z : cyclotomicClosure, z ^ m = 1 → σ z = z := by
  intro z hz
  apply hσ z
  apply mem_cyclotomicField_of_pow_eq_one
  exact congrArg (fun z : cyclotomicClosure => (z : ℂ)) hz

theorem lineGroup_finite {E : Type*} [Group E] [Finite E] [IsCyclic E] :
    Finite (E →* ℂˣ) := by
  let : CommGroup E := IsCyclic.commGroup
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent E) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity E ℂ).some
  exact Finite.of_injective e e.injective

theorem lineGroup_card {E : Type*} [Group E] [Finite E] [IsCyclic E] :
    Nat.card (E →* ℂˣ) = Nat.card E := by
  let : CommGroup E := IsCyclic.commGroup
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent E) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity E ℂ

theorem lineGroup_cyclic {E : Type*} [Group E] [Finite E] [IsCyclic E] :
    IsCyclic (E →* ℂˣ) := by
  let : CommGroup E := IsCyclic.commGroup
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent E) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity E ℂ).some
  exact isCyclic_of_injective e.toMonoidHom e.injective

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (θ : Irr N) (X : CharacterExtensions N θ)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure) (hθ : θ.field ≤ K)
    (hA : BrauerRealisationInput A)
    (Δ : Subgroup (IntermediateField.restrict hK).fixingSubgroup)
    (hroots : ∀ σ : Δ, ∀ z : cyclotomicClosure,
      z ^ Nat.card (A ⧸ N) = 1 → σ.val.val z = z)

/-- The homomorphism law is proved from the actual Galois return cocycle;
it is not an input. The source subgroup Δ need not be finite. -/
def hom (hroots : ∀ σ : Δ, ∀ z : cyclotomicClosure,
    z ^ Nat.card (A ⧸ N) = 1 → σ.val.val z = z) : Δ →* (A ⧸ N →* ℂˣ) where
  toFun σ := CyclicNormExtensionReturns.returnLine N θ X K hK hθ hA σ.val
  map_one' := CyclicNormExtensionReturns.returnLine_eq_one_of_fixed
    N θ X K hK hθ hA 1 (by intro z hz; rfl)
  map_mul' σ τ := by
    change CyclicNormExtensionReturns.returnLine N θ X K hK hθ hA
      (σ.val * τ.val) = _
    rw [CyclicNormExtensionReturns.returnLine_mul]
    rw [coefficient_eq_self_of_roots_fixed σ.val.val (hroots σ)]

@[simp] theorem hom_apply (σ : Δ) :
    hom N θ X K hK hθ hA Δ hroots σ =
      CyclicNormExtensionReturns.returnLine N θ X K hK hθ hA σ.val := rfl

theorem hom_smul (σ : Δ) :
    hom N θ X K hK hθ hA Δ hroots σ • X =
      CharacterExtensions.galois N θ hA σ.val.val
        (ExtensionGaloisCocycleAction.fixes_theta N θ K hK hθ σ.val) X :=
  CyclicNormExtensionReturns.returnLine_smul N θ X K hK hθ hA σ.val

theorem image_finite [IsCyclic (A ⧸ N)] :
    Finite (hom N θ X K hK hθ hA Δ hroots).range := by
  let : Finite (A ⧸ N →* ℂˣ) := lineGroup_finite
  infer_instance

theorem image_cyclic [IsCyclic (A ⧸ N)] :
    IsCyclic (hom N θ X K hK hθ hA Δ hroots).range := by
  let : IsCyclic (A ⧸ N →* ℂˣ) := lineGroup_cyclic
  infer_instance

theorem image_card_dvd [IsCyclic (A ⧸ N)] :
    Nat.card (hom N θ X K hK hθ hA Δ hroots).range ∣ Nat.card (A ⧸ N) := by
  rw [← lineGroup_card (E := A ⧸ N)]
  exact Subgroup.card_subgroup_dvd_card _

/-- A nontrivial actual return image supplies an automorphism whose
actual quotient return line has exact order two or three. -/
theorem exists_prime_order_return [IsCyclic (A ⧸ N)] {a b : ℕ}
    (hcard : Nat.card (A ⧸ N) = 2 ^ a * 3 ^ b)
    (hne : hom N θ X K hK hθ hA Δ hroots ≠ 1) :
    ∃ r : ℕ, (r = 2 ∨ r = 3) ∧ ∃ σ : Δ,
      orderOf (CyclicNormExtensionReturns.returnLine N θ X K hK hθ hA σ.val) = r := by
  let : Finite (A ⧸ N →* ℂˣ) := lineGroup_finite
  exact TwoPrimeGroupImage.exists_prime_order_map
    (hom N θ X K hK hθ hA Δ hroots) (lineGroup_card.trans hcard) hne

end Feit.ExtensionReturnHom
