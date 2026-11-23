import Feit.TensorCharacterNormalization
import Feit.ComponentWreathEmbedding

/-!
# Character normalization for the actual component-cover action

The cover automorphisms and their coordinate permutation are constructed by
the preceding universal-cover and simple-product theorems. Invariance of the
character downstairs therefore gives invariance of its inflated tensor
character and the exact transport identities for its irreducible factors.
No coordinate-action or factor-equality premise is added here.
-/

noncomputable section

namespace Feit.ComponentTensorNormalization

universe u

variable {S T I N A : Type u} [Group S] [Finite S] [IsSimpleGroup S]
  [Group T] [Finite T] [Group N] [Group A] [Fintype I] [DecidableEq I]
  (C : UniversalPerfectCentralCover T S) (hna : ∃ x y : S, x * y ≠ y * x)
  (F : (I → T) →* N) (hF : Function.Surjective F)
  (φ : N →* (I → S)) (hc : φ.ker ≤ Subgroup.center N)
  (hcompat : φ.comp F = UniversalProductCoordinates.productProjection C)
  (r : A →* MulAut N)

/-- The genuine lifted action on the product cover. -/
def liftedAction : A →* MulAut (I → T) :=
  (componentAutomorphismLift (fun _ : I => C) F hF φ hc hcompat).comp r

/-- The coordinate permutation obtained from the actual quotient action. -/
def permutation : A →* Equiv.Perm I :=
  PermutationWreathProduct.projection.comp
    ((ComponentWreathEmbedding.wreathHom C hna F φ hc hcompat).comp r)

/-- The genuine coordinate automorphisms of the universal cover. -/
def component (a : A) (i : I) : MulAut T :=
  (ComponentWreathEmbedding.wreathHom C hna F φ hc hcompat (r a)).left i

omit [Finite T] in
theorem coordinate_action (a : A) (i : I) (t : T) :
    liftedAction C F hF φ hc hcompat r a (Pi.mulSingle i t) =
      Pi.mulSingle (permutation C hna F φ hc hcompat r a i)
        (component C hna F φ hc hcompat r a i t) :=
  ComponentWreathEmbedding.lift_mulSingle C hna F hF φ hc hcompat (r a) i t

omit [Finite S] [IsSimpleGroup S] [Finite T] in
/-- Invariance of the inflated tensor function is derived from the actual
cover projection and invariance of the original character. -/
theorem tensor_invariant
    (θ : OrdinaryIrreducibleCharacter N)
    (hθ : ∀ a n, θ.character (r a n) = θ.character n)
    (χ : I → OrdinaryIrreducibleCharacter T)
    (hχ : ∀ x, θ.character (F x) = tensorProductCharacter χ x)
    (a : A) (x : I → T) :
    tensorProductCharacter χ (liftedAction C F hF φ hc hcompat r a x) =
      tensorProductCharacter χ x := by
  rw [← hχ, ← hχ]
  change θ.character (F (componentAutomorphismLift (fun _ : I => C)
    F hF φ hc hcompat (r a) x)) = _
  rw [componentAutomorphismLift_projection]
  exact hθ a (F x)

include hF in
/-- Each factor is carried to the factor at the actual permuted coordinate. -/
theorem factor_transport
    (θ : OrdinaryIrreducibleCharacter N)
    (hθ : ∀ a n, θ.character (r a n) = θ.character n)
    (χ : I → OrdinaryIrreducibleCharacter T)
    (hχ : ∀ x, θ.character (F x) = tensorProductCharacter χ x)
    (a : A) (i : I) (t : T) :
    (χ (permutation C hna F φ hc hcompat r a i)).character
      (component C hna F φ hc hcompat r a i t) = (χ i).character t := by
  exact tensor_factor_character_transport χ
    (liftedAction C F hF φ hc hcompat r a)
    (permutation C hna F φ hc hcompat r a)
    (component C hna F φ hc hcompat r a)
    (coordinate_action C hna F hF φ hc hcompat r a)
    (tensor_invariant C F hF φ hc hcompat r θ hθ χ hχ a) i t

include hF in
/-- Chosen transports make every factor equal to the basepoint character. -/
theorem transported_factors_equal
    (θ : OrdinaryIrreducibleCharacter N)
    (hθ : ∀ a n, θ.character (r a n) = θ.character n)
    (χ : I → OrdinaryIrreducibleCharacter T)
    (hχ : ∀ x, θ.character (F x) = tensorProductCharacter χ x)
    (i₀ : I) (transport : I → A)
    (htransport : ∀ i, permutation C hna F φ hc hcompat r (transport i) i₀ = i)
    (i : I) (t : T) :
    (χ i).character
      (basepointComponentTransport (component C hna F φ hc hcompat r) i₀ transport i t) =
        (χ i₀).character t := by
  exact transported_tensor_factors_equal χ
    (liftedAction C F hF φ hc hcompat r)
    (permutation C hna F φ hc hcompat r)
    (component C hna F φ hc hcompat r)
    (coordinate_action C hna F hF φ hc hcompat r)
    (tensor_invariant C F hF φ hc hcompat r θ hθ χ hχ)
    i₀ transport htransport i t

include hF in
/-- The normalized components of the actual lifted action fix the common
irreducible character, giving the character-stabilizer part of the wreath reduction. -/
theorem normalized_components_fix_character
    (θ : OrdinaryIrreducibleCharacter N)
    (hθ : ∀ a n, θ.character (r a n) = θ.character n)
    (χ : I → OrdinaryIrreducibleCharacter T)
    (hχ : ∀ x, θ.character (F x) = tensorProductCharacter χ x)
    (i₀ : I) (transport : I → A)
    (htransport : ∀ i, permutation C hna F φ hc hcompat r (transport i) i₀ = i)
    (a : A) (i : I) (t : T) :
    (χ i₀).character (normalizedComponentMap
      (permutation C hna F φ hc hcompat r) (component C hna F φ hc hcompat r)
      i₀ transport a i t) = (χ i₀).character t := by
  exact normalizedComponentMap_fixes_character χ
    (liftedAction C F hF φ hc hcompat r)
    (permutation C hna F φ hc hcompat r)
    (component C hna F φ hc hcompat r)
    (coordinate_action C hna F hF φ hc hcompat r)
    (tensor_invariant C F hF φ hc hcompat r θ hθ χ hχ)
    i₀ transport htransport a i t

end Feit.ComponentTensorNormalization
