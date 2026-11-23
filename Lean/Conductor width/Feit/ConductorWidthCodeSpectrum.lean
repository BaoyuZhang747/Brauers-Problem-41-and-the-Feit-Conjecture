import Feit.ConductorWidthCodeTensor
import Feit.ConductorWidthTensorSpectrum
import Feit.ConductorWidthSimpleFaithful

/-! # The actual spectral witness inside the code group's normal base

Cauchy and the actual factor actions supply the witness. Character
equivalence transports its nonzero eigenvector to the retained ordinary
representation; the injective normal inclusion preserves element order.
-/

noncomputable section
namespace Feit.ConductorWidth.CodeProduct
open scoped BigOperators Function
open ConjectureE

universe u
variable {n : ℕ} (A : Fin n → Type u) [∀ i, Group (A i)] [∀ i, Finite (A i)]
  (π : ∀ i, A i →* Multiplicative (ZMod 2))
  (B : Submodule (ZMod 2) (Fin n → ZMod 2))
  (η : ∀ i, OrdinaryIrreducibleCharacter (A i))
  (hη : ∀ i, Representation.IsIrreducible ((η i).representation.comp (π i).ker.subtype))

theorem code_prime_spectral (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (hcop : Pairwise (Nat.Coprime on p)) (hdiv : ∀ i, p i ∣ Nat.card ((π i).ker))
    (hfaith : ∀ i, Function.Injective (OrdinaryIrreducibleCharacter.ofRepresentation
      ((η i).representation.comp (π i).ker.subtype) (hη i)).representation)
    (hrat : ∀ i, ∀ g : (π i).ker, ∃ r : ℚ, (η i).character g.val = (r : ℂ)) :
    ∃ g : codeSubgroup A π B, ∃ z : ℂ,
      g ∈ (normalMap A π B).range ∧ orderOf g = ∏ i, p i ∧ orderOf z = ∏ i, p i ∧
      HasScalar (codeOrdinary A π B η hη).representation g z ∧
      ∀ k : ℤ, ∃ r : ℚ, (codeOrdinary A π B η hη).character (g ^ k) = (r : ℂ) := by
  let ρ := fun i => OrdinaryIrreducibleCharacter.ofRepresentation
    ((η i).representation.comp (π i).ker.subtype) (hη i)
  have hρrat : ∀ i g, ∃ r : ℚ, (ρ i).character g = (r : ℂ) := by
    intro i g
    change ∃ r : ℚ, (OrdinaryIrreducibleCharacter.ofRepresentation _ _).character g = _
    rw [OrdinaryIrreducibleCharacter.ofRepresentation_character]
    exact hrat i g
  obtain ⟨g, z, hg, hz, hs, _⟩ := finExternalTensor_prime_spectral n
    (fun i => (π i).ker) ρ p hp hcop hdiv hfaith hρrat
  let χ := codeOrdinary A π B η hη
  let ψ := normalTensor A π η hη
  letI : Representation.IsIrreducible ψ.representation := ψ.irreducible
  have hc : ψ.representation.character =
      Representation.character (χ.representation.comp (normalMap A π B)) := by
    funext x
    change ψ.character x = (codeOrdinary A π B η hη).character (normalMap A π B x)
    rw [codeOrdinary_character]
    exact (congrFun (normal_character A π B η hη) x).symm
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left
    ψ.representation (χ.representation.comp (normalMap A π B)) hc
  refine ⟨normalMap A π B g, z, ⟨g, rfl⟩,
    (orderOf_injective _ (normalMap_injective A π B) g).trans hg, hz,
    hasScalar_of_equiv e hs, ?_⟩
  intro k
  obtain ⟨r, hr⟩ := finExternalTensor_rational n (fun i => (π i).ker) ρ hρrat (g ^ k)
  refine ⟨r, ?_⟩
  rw [← map_zpow]
  exact (congrFun hc (g ^ k)).symm.trans hr

theorem code_prime_spectral_local [∀ i, IsSimpleGroup ((π i).ker)]
    (hnt : ∀ i, (fun x : (π i).ker => (η i).character x.val) ≠ fun _ => 1)
    (z : Fin n → ℂ)
    (hv : ∀ i a, ∃ r : ℚ, (η i).character a = (r : ℂ) * z i ^ ((π i a).toAdd).val)
    (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hdiv : ∀ i, p i ∣ Nat.card ((π i).ker)) :
    ∃ g : codeSubgroup A π B, ∃ w : ℂ,
      g ∈ (normalMap A π B).range ∧ orderOf g = ∏ i, p i ∧ orderOf w = ∏ i, p i ∧
      HasScalar (codeOrdinary A π B η hη).representation g w ∧
      ∀ k : ℤ, ∃ r : ℚ, (codeOrdinary A π B η hη).character (g ^ k) = (r : ℂ) := by
  apply code_prime_spectral A π B η hη p hp
    (fun i j hij => (Nat.coprime_primes (hp i) (hp j)).mpr (fun he => hij (hinj he))) hdiv
  · intro i
    apply simple_irreducible_faithful_of_nontrivial
    rw [OrdinaryIrreducibleCharacter.ofRepresentation_character]
    exact hnt i
  · intro i g
    obtain ⟨r, hr⟩ := hv i g.val
    refine ⟨r, ?_⟩
    have hπ : π i g.val = 1 := g.property
    simpa [hπ] using hr

end Feit.ConductorWidth.CodeProduct
