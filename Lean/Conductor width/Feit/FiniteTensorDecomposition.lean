import Feit.BinaryTensorDecomposition
import Feit.CharacterTransport
import Feit.LinearCharacters
import Mathlib.Algebra.BigOperators.Fin

/-!
# Actual external tensor decompositions for finitely many factors

Iteration of the proved binary theorem gives both an actual irreducible
coordinate realization of the external tensor product and an actual
representation equivalence for every irreducible of a product indexed by
`Fin n`. The zero-factor representation is treated explicitly.
-/

noncomputable section

namespace Feit

universe u

/-- Split the first factor from an actual dependent finite product group. -/
def finProductSplit {n : ℕ} (G : Fin (n + 1) → Type u) [∀ i, Group (G i)] :
    (∀ i, G i) ≃* G 0 × (∀ i : Fin n, G i.succ) where
  toFun g := (g 0, fun i => g i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv g := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  right_inv p := rfl
  map_mul' _ _ := rfl

namespace OrdinaryIrreducibleCharacter

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]

/-- The actual binary external tensor product, transported to coordinates. -/
def externalTensor (χ : OrdinaryIrreducibleCharacter G)
    (ψ : OrdinaryIrreducibleCharacter H) : OrdinaryIrreducibleCharacter (G × H) := by
  let : Representation.IsIrreducible χ.representation := χ.irreducible
  let : Representation.IsIrreducible ψ.representation := ψ.irreducible
  let : Representation.IsIrreducible (Feit.externalTensor χ.representation ψ.representation) :=
    Feit.externalTensor_irreducible χ.representation ψ.representation
  exact ordinaryRealization (Feit.externalTensor χ.representation ψ.representation)

@[simp]
theorem externalTensor_character (χ : OrdinaryIrreducibleCharacter G)
    (ψ : OrdinaryIrreducibleCharacter H) (g : G) (h : H) :
    (χ.externalTensor ψ).character (g, h) = χ.character g * ψ.character h := by
  let : Representation.IsIrreducible χ.representation := χ.irreducible
  let : Representation.IsIrreducible ψ.representation := ψ.irreducible
  let : Representation.IsIrreducible (Feit.externalTensor χ.representation ψ.representation) :=
    Feit.externalTensor_irreducible χ.representation ψ.representation
  change (ordinaryRealization (Feit.externalTensor χ.representation ψ.representation)).character
    (g, h) = _
  rw [ordinaryRealization_character, Feit.externalTensor_character]
  rfl

end OrdinaryIrreducibleCharacter

/-- The iterated actual external tensor product, retaining finite coordinates
after each binary tensor operation. -/
def finExternalTensor : (n : ℕ) → (G : Fin n → Type u) → [∀ i, Group (G i)] →
    [∀ i, Finite (G i)] → (∀ i, OrdinaryIrreducibleCharacter (G i)) →
      OrdinaryIrreducibleCharacter (∀ i, G i)
  | 0, _, _, _, _ => OrdinaryIrreducibleCharacter.ofLinearCharacter 1
  | n + 1, G, _, _, χ =>
      ((χ 0).externalTensor
        (finExternalTensor n (fun i => G i.succ) (fun i => χ i.succ))).pullback
          (finProductSplit G).toMonoidHom (finProductSplit G).surjective

theorem finExternalTensor_character (n : ℕ) (G : Fin n → Type u)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (χ : ∀ i, OrdinaryIrreducibleCharacter (G i)) (g : ∀ i, G i) :
    (finExternalTensor n G χ).character g = ∏ i, (χ i).character (g i) := by
  induction n with
  | zero => simp [finExternalTensor]
  | succ n ih =>
    change ((χ 0).externalTensor
      (finExternalTensor n (fun i => G i.succ) (fun i => χ i.succ))).character
      (g 0, fun i => g i.succ) = _
    rw [OrdinaryIrreducibleCharacter.externalTensor_character, ih, Fin.prod_univ_succ]

/-- Every irreducible character of a finite product has actual irreducible
factor characters whose independent value product is its trace function. -/
theorem exists_fin_external_character_factors :
    ∀ (n : ℕ) (G : Fin n → Type u) [∀ i, Group (G i)] [∀ i, Finite (G i)]
      (χ : OrdinaryIrreducibleCharacter (∀ i, G i)),
      ∃ ρ : ∀ i, OrdinaryIrreducibleCharacter (G i),
        χ.character = fun g => ∏ i, (ρ i).character (g i) := by
  intro n
  induction n with
  | zero =>
    intro G _ _ χ
    refine ⟨(fun i => Fin.elim0 i), ?_⟩
    funext g
    have hg : g = 1 := Subsingleton.elim _ _
    let : IsMulCommutative (∀ i, G i) := IsMulCommutative.of_comm (fun _ _ => Subsingleton.elim _ _)
    have hdegree : χ.degree = 1 := χ.degree_eq_one_of_isMulCommutative
    simp [hg, hdegree]
  | succ n ih =>
    intro G _ _ χ
    let χ' := χ.pullback (finProductSplit G).symm.toMonoidHom (finProductSplit G).symm.surjective
    let : Representation.IsIrreducible χ'.representation := χ'.irreducible
    obtain ⟨ρ, ψ, hprod⟩ := exists_external_character_product χ'.representation
    obtain ⟨τ, hτ⟩ := ih (fun i => G i.succ) ψ
    refine ⟨Fin.cons ρ τ, ?_⟩
    funext g
    have h := congrFun hprod (finProductSplit G g)
    change χ.character ((finProductSplit G).symm (finProductSplit G g)) =
      ρ.character (g 0) * ψ.character (fun i => g i.succ) at h
    rw [(finProductSplit G).symm_apply_apply] at h
    rw [h, hτ, Fin.prod_univ_succ]
    rfl

/-- The finite-factor character decomposition is an actual equivalence with
the constructed iterated tensor representation. -/
theorem exists_fin_externalTensor_equiv (n : ℕ) (G : Fin n → Type u)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (χ : OrdinaryIrreducibleCharacter (∀ i, G i)) :
    ∃ ρ : ∀ i, OrdinaryIrreducibleCharacter (G i),
      Nonempty (Representation.Equiv (finExternalTensor n G ρ).representation χ.representation) := by
  obtain ⟨ρ, hρ⟩ := exists_fin_external_character_factors n G χ
  refine ⟨ρ, OrdinaryIrreducibleCharacter.nonempty_equiv_of_character_eq ?_⟩
  rw [hρ]
  funext g
  exact finExternalTensor_character n G ρ g

end Feit
