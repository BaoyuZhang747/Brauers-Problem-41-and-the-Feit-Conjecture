import Feit.LinearCharacters
import Feit.InductionConstituents
import Feit.NormalizedMackeyRestriction
import Feit.OuterActions

/-!
# Actual constituents above an invariant linear character

Coinduction and Frobenius reciprocity construct an ordinary constituent.
The literal simultaneous eigenspace is an ambient subrepresentation when
the linear character is invariant. Irreducibility therefore forces the
entire restriction to act by the prescribed scalars. No extension of the
linear character, or restriction multiplicity, is assumed.
-/

noncomputable section
open scoped BigOperators Classical

namespace Feit.InvariantLinearConstituentR2

variable {U V : Type*} [Group U] (N : Subgroup U) [N.Normal]
  (θ : N →* ℂˣ) [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ U V)
  (hinv : ∀ u : U, ∀ n : N, θ (conjugationAction N u n) = θ n)

/-- The actual simultaneous `θ`-eigenspace, stable under the ambient group. -/
def eigenspace : Subrepresentation ρ where
  toSubmodule :=
    { carrier := {v | ∀ n : N, ρ (n : U) v = (θ n : ℂ) • v}
      zero_mem' := by simp
      add_mem' := by
        intro v w hv hw n
        simp only [map_add, hv n, hw n, smul_add]
      smul_mem' := by
        intro c v hv n
        simp only [map_smul, hv n, smul_comm c] }
  apply_mem_toSubmodule u v hv := by
    intro n
    have he : (n : U) * u = u * (conjugationAction N u⁻¹ n : U) := by
      change (n : U) * u = u * (u⁻¹ * n * (u⁻¹)⁻¹)
      group
    calc
      ρ (n : U) (ρ u v) = ρ ((n : U) * u) v := by rw [map_mul, Module.End.mul_apply]
      _ = ρ (u * (conjugationAction N u⁻¹ n : U)) v := congrArg (fun g => ρ g v) he
      _ = ρ u (ρ (conjugationAction N u⁻¹ n : U) v) := by rw [map_mul, Module.End.mul_apply]
      _ = (θ n : ℂ) • ρ u v := by rw [hv, map_smul, hinv]

/-- Every actual map from the linear representation lands in the eigenspace. -/
theorem intertwiner_mem_eigenspace
    (f : Representation.IntertwiningMap (linearCharacterRepresentation θ) (ρ.comp N.subtype))
    (v : Fin 1 → ℂ) : f v ∈ eigenspace N θ ρ hinv := by
  intro n
  have h := Representation.IntertwiningMap.isIntertwining _ _ f n v
  change f ((θ n : ℂ) • v) = ρ (n : U) (f v) at h
  rw [map_smul] at h
  exact h.symm

include hinv in
/-- An irreducible representation above an invariant linear character has
the actual scalar normal action, without a prescribed multiplicity. -/
theorem scalar_of_above [Representation.IsIrreducible ρ]
    (habove : ∃ f : Representation.IntertwiningMap
      (linearCharacterRepresentation θ) (ρ.comp N.subtype), f ≠ 0) (n : N) :
    ρ (n : U) = (θ n : ℂ) • (1 : Module.End ℂ V) := by
  obtain ⟨f, hf⟩ := habove
  have hne : eigenspace N θ ρ hinv ≠ ⊥ := by
    intro he
    apply hf
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hv := intertwiner_mem_eigenspace N θ ρ hinv f v
    rw [he] at hv
    exact hv
  have ht : eigenspace N θ ρ hinv = ⊤ := (eq_bot_or_eq_top _).resolve_left hne
  apply LinearMap.ext
  intro v
  have hv : v ∈ eigenspace N θ ρ hinv := by rw [ht]; trivial
  exact hv n

variable [FiniteDimensional ℂ V]

include hinv in
theorem character_on_normal [Representation.IsIrreducible ρ]
    (habove : ∃ f : Representation.IntertwiningMap
      (linearCharacterRepresentation θ) (ρ.comp N.subtype), f ≠ 0) (n : N) :
    ρ.character (n : U) = (Module.finrank ℂ V : ℂ) * (θ n : ℂ) := by
  change LinearMap.trace ℂ V (ρ (n : U)) = _
  rw [scalar_of_above N θ ρ hinv habove n]
  simp [mul_comm]

omit [N.Normal] in
/-- Actual coinduction supplies an ordinary irreducible above every linear
character of a subgroup of a finite group. -/
theorem exists_above [Finite U] :
    ∃ χ : OrdinaryIrreducibleCharacter U,
      ∃ f : Representation.IntertwiningMap (linearCharacterRepresentation θ)
        (χ.representation.comp N.subtype), f ≠ 0 := by
  let : Fintype U := Fintype.ofFinite U
  let : Fintype N := Fintype.ofFinite N
  let τ := OrdinaryIrreducibleCharacter.ofLinearCharacter θ
  let σ := finiteInducedRepresentation N τ.representation
  have hchar : σ.character 1 = (N.index : ℂ) := by
    rw [finiteInducedRepresentation_character]
    change inducedCharacterFunction N τ.character 1 = _
    rw [NormalizedMackeyRestriction.induced_degree]
    simp [τ]
  let : Nontrivial (Representation.coindV N.subtype τ.representation) := by
    by_contra hn
    let : Subsingleton (Representation.coindV N.subtype τ.representation) :=
      not_nontrivial_iff_subsingleton.mp hn
    have hz : σ.character 1 = 0 := by
      rw [Representation.char_one, Module.finrank_zero_of_subsingleton, Nat.cast_zero]
    have hi : (N.index : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
    exact hi (hchar.symm.trans hz)
  obtain ⟨χ, f, hf⟩ := exists_ordinary_irreducible_intertwiner σ
  let e := coindFrobeniusEquiv N τ.representation χ.representation
  have hg : e.symm f ≠ 0 := by
    intro hz
    apply hf
    exact e.symm.injective (hz.trans (map_zero e.symm).symm)
  have hp := (characterInnerProduct_ne_zero_iff_nonzero_intertwiner
    (χ.representation.comp N.subtype) τ.representation).mpr ⟨e.symm f, hg⟩
  rw [characterInnerProduct_comm] at hp
  exact ⟨χ, (characterInnerProduct_ne_zero_iff_nonzero_intertwiner
    τ.representation (χ.representation.comp N.subtype)).mp hp⟩

end Feit.InvariantLinearConstituentR2
