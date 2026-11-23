import Feit.TensorCentralKernel
import Feit.WreathCoordinateAction

/-!
# The prescribed character and kernel after component normalization

Changing coordinates by the proved factor transports turns the inflated
character into an actual uniform tensor character. Faithfulness of the
original central character then identifies the new covering kernel with
the uniform product central-character kernel.
-/

noncomputable section

namespace Feit.ComponentNormalizedCharacter

open PermutationWreathProduct

variable {T N : Type*} [Group T] [Finite T] [Group N]
  (n : ℕ) (F : (Fin n → T) →* N) (hF : Function.Surjective F)
  (hc : F.ker ≤ Subgroup.center (Fin n → T))
  (θ : OrdinaryIrreducibleCharacter N)
  (χ : Fin n → OrdinaryIrreducibleCharacter T)
  (hχ : ∀ x, θ.character (F x) = ∏ i, (χ i).character (x i))
  (ρ : OrdinaryIrreducibleCharacter T) (u : Fin n → MulAut T)
  (hu : ∀ i t, (χ i).character (u i t) = ρ.character t)

include hχ hu in
omit [Finite T] in
/-- The actual normalized covering map inflates the original character to
the uniform product of the recovered base character. -/
theorem normalized_trace (x : Fin n → T) :
    θ.character (normalizedCover F u x) = ∏ i, ρ.character (x i) := by
  rw [normalizedCover_apply, hχ]
  exact Finset.prod_congr rfl (fun i _ => hu i (x i))

include hχ hu in
theorem normalized_tensor_character :
    (θ.pullback (normalizedCover F u) (normalizedCover_surjective F hF u)).character =
      (finExternalTensor n (fun _ => T) (fun _ => ρ)).character := by
  funext x
  change θ.character (normalizedCover F u x) = _
  rw [normalized_trace n F θ χ hχ ρ u hu, finExternalTensor_character]

include hF hc hχ hu in
/-- The source's normalized W is exactly the product scalar kernel, not
merely a subgroup killed by the tensor representation. -/
theorem normalized_kernel_eq
    (hθ : Function.Injective θ.centralCharacter) :
    (normalizedCover F u).ker =
      (productCentralCharacter (fun _ : Fin n => T) (fun _ => ρ)).ker.map
        (Subgroup.center (Fin n → T)).subtype := by
  exact (productCentralCharacter_ker_eq_cover_kernel n (fun _ => T)
    (normalizedCover F u) (normalizedCover_surjective F hF u)
    (normalizedCover_kernel_central F hc u) θ hθ (fun _ => ρ)
    (normalized_tensor_character n F hF θ χ hχ ρ u hu)).symm

include hχ hu in
omit [Finite T] in
/-- On the quotient identified with the original group, the prescribed
character has exactly the uniform tensor trace on every quotient representative. -/
theorem quotient_trace (x : Fin n → T) :
    θ.character (normalizedQuotientEquiv F hF u
      (QuotientGroup.mk' (normalizedCover F u).ker x)) =
      ∏ i, ρ.character (x i) :=
  normalized_trace n F θ χ hχ ρ u hu x

end Feit.ComponentNormalizedCharacter
