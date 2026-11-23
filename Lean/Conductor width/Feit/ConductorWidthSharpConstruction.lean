import Feit.ConductorWidthSharpArithmetic
import Feit.ConductorWidthCodeCertification

/-! # The sharpness deduction with precise coordinate inputs

The repeated simplex code is constructed here. The resulting group and
character are the actual code-group restriction, not supplied outcomes.
The unitary-coordinate hypotheses remain to be discharged separately.
-/

noncomputable section
namespace Feit.ConductorWidth.CodeProduct
open scoped BigOperators

universe u
theorem sharp_code_construction {t : ℕ} (ht : 0 < t)
    (A : Fin t → Type u) [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (π : ∀ i, A i →* Multiplicative (ZMod 2))
    (η : ∀ i, OrdinaryIrreducibleCharacter (A i)) (z : Fin t → ℂ)
    (hη : ∀ i, Representation.IsIrreducible ((η i).representation.comp (π i).ker.subtype))
    [∀ i, IsSimpleGroup ((π i).ker)]
    (hne : Pairwise (fun i j => ¬ Nonempty ((π i).ker ≃* (π j).ker)))
    (hna : ∀ i, ∃ x y : (π i).ker, x * y ≠ y * x)
    (hprim : ∀ i, (OrdinaryIrreducibleCharacter.ofRepresentation
      ((η i).representation.comp (π i).ker.subtype) (hη i)).IsPrimitive)
    (hnt : ∀ i, (fun x : (π i).ker => (η i).character x.val) ≠ fun _ => 1)
    (hc : ∀ i, Subgroup.centralizer ((π i).ker : Set (A i)) = ⊥)
    (hv : ∀ i a, ∃ r : ℚ, (η i).character a = (r : ℂ) * z i ^ ((π i a).toAdd).val)
    (ho : ∀ i, ∃ a : A i, π i a = Multiplicative.ofAdd (1 : ZMod 2) ∧ (η i).character a ≠ 0)
    (p : Fin t → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hmod : ∀ i, p i % 12 = 7)
    (hmem : ∀ i, z i ∈ cyclotomicField (p i))
    (hirr : ∀ i, z i ∉ (⊥ : IntermediateField ℚ ℂ))
    (hsq : ∀ i, z i ^ 2 ∈ (⊥ : IntermediateField ℚ ℂ))
    (hdiv : ∀ i, p i ∣ Nat.card ((π i).ker)) :
    ∃ B : Submodule (ZMod 2) (Fin t → ZMod 2),
      let χ := codeOrdinary A π B η hη
      Code.FullSupport B ∧ χ.IsPrimitive ∧ Function.Injective χ.representation ∧
      Odd (characterConductor χ.character) ∧ Squarefree (characterConductor χ.character) ∧
      (characterConductor χ.character).primeFactors.card = t ∧
      cyclicWidth χ.character = Nat.log2 (t + 1) ∧
      width χ.character = Nat.log2 (t + 1) ∧
      fieldWidth χ.character = Nat.log2 (t + 1) ∧
      Feit.ConductorWidthTrace.galoisGeneratorNumber χ = Nat.log2 (t + 1) := by
  obtain ⟨B, hB, hcover, hdim⟩ := exists_sharp_binary_code t ht
  have h := code_construction A π B hB η z hη hne hna hprim hnt hc hv ho
    p hp hinj hmem hirr hsq hdiv
  rcases h with ⟨hprimitive, hfaithful, hconductor, hw, hwc, hvdim, hgrank, _, _⟩
  have hodd : ∀ i, Odd (p i) := by
    intro i
    rw [Nat.odd_iff]
    have hi := hmod i
    omega
  refine ⟨B, hB, hprimitive, hfaithful, ?_, ?_, ?_, hwc.trans hcover,
    hw.trans hcover, hvdim.trans hdim, hgrank.trans hdim⟩
  · rw [hconductor]
    exact prime_product_odd p hodd
  · rw [hconductor]
    exact prime_product_squarefree p hp hinj
  · rw [hconductor]
    exact prime_product_card p hp hinj

end Feit.ConductorWidth.CodeProduct
