import Feit.ConductorWidthPrimitiveProduct
import Feit.ConductorWidthPrimitiveExtension
import Feit.ConductorWidthTensorFaithful
import Feit.ConductorWidthSimpleFaithful

/-! The literal conclusion of manuscript Lemma 3.2. Nontriviality is
inequality with the principal trace character; faithfulness is injectivity
of the retained representation, and primitivity excludes actual ordinary
induction from every proper subgroup. -/

noncomputable section
namespace Feit.ConductorWidth
universe u

theorem faithful_primitive_tensor
    (n : ℕ) (S : Fin n → Type u) [∀ i, Group (S i)] [∀ i, Finite (S i)]
    [∀ i, IsSimpleGroup (S i)]
    (ρ : ∀ i, OrdinaryIrreducibleCharacter (S i))
    (hne : Pairwise (fun i j => ¬ Nonempty (S i ≃* S j)))
    (hna : ∀ i, ∃ x y : S i, x * y ≠ y * x)
    (hp : ∀ i, (ρ i).IsPrimitive)
    (hnt : ∀ i, (ρ i).character ≠ fun _ => 1) :
    (finExternalTensor n S ρ).IsPrimitive ∧
      Function.Injective (finExternalTensor n S ρ).representation :=
  ⟨finExternalTensor_isPrimitive n S ρ hne hp,
    finExternalTensor_injective_of_nonabelian_simple n S ρ hna
      (fun i => simple_irreducible_faithful_of_nontrivial (ρ i) (hnt i))⟩

theorem primitive_tensor_extension
    (n : ℕ) (S : Fin n → Type u) [∀ i, Group (S i)] [∀ i, Finite (S i)]
    [∀ i, IsSimpleGroup (S i)]
    (ρ : ∀ i, OrdinaryIrreducibleCharacter (S i))
    (hne : Pairwise (fun i j => ¬ Nonempty (S i ≃* S j)))
    (hp : ∀ i, (ρ i).IsPrimitive)
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (e : N ≃* (∀ i, S i)) (χ : OrdinaryIrreducibleCharacter G)
    (hext : ∀ x : N, χ.character x.val = (finExternalTensor n S ρ).character (e x)) :
    χ.IsPrimitive := by
  let θ := (finExternalTensor n S ρ).pullbackOfEquiv e
  apply primitive_extension N θ χ ?_ hext
  exact (OrdinaryIrreducibleCharacter.isPrimitive_pullbackOfEquiv_iff _ e).mpr
    (finExternalTensor_isPrimitive n S ρ hne hp)

theorem faithful_primitive_tensor_extension
    (n : ℕ) (S : Fin n → Type u) [∀ i, Group (S i)] [∀ i, Finite (S i)]
    [∀ i, IsSimpleGroup (S i)]
    (ρ : ∀ i, OrdinaryIrreducibleCharacter (S i))
    (hne : Pairwise (fun i j => ¬ Nonempty (S i ≃* S j)))
    (hna : ∀ i, ∃ x y : S i, x * y ≠ y * x)
    (hp : ∀ i, (ρ i).IsPrimitive)
    (hnt : ∀ i, (ρ i).character ≠ fun _ => 1)
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (e : N ≃* (∀ i, S i)) (χ : OrdinaryIrreducibleCharacter G)
    (hext : ∀ x : N, χ.character x.val = (finExternalTensor n S ρ).character (e x))
    (hc : Subgroup.centralizer (N : Set G) = ⊥) :
    χ.IsPrimitive ∧ Function.Injective χ.representation := by
  have hρ := faithful_primitive_tensor n S ρ hne hna hp hnt
  let θ := (finExternalTensor n S ρ).pullbackOfEquiv e
  apply faithful_primitive_extension N θ χ ?_ (hρ.2.comp e.injective) hext hc
  exact (OrdinaryIrreducibleCharacter.isPrimitive_pullbackOfEquiv_iff _ e).mpr hρ.1

end Feit.ConductorWidth
