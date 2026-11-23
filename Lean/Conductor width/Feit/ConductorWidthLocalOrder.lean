import Feit.ConductorWidthLocalVectors
import Feit.ConductorWidthBasis

/-! The threshold configuration on the actual character-field Galois group.
The local groups have order two and are exactly the lines of one actual
binary subspace, without any assumed classification of the configuration. -/

noncomputable section
namespace Feit.ConductorWidthTrace
open ConductorWidth
open scoped IsMulCommutative

variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)
attribute [local instance] characterFieldFinite characterFieldAbelian

variable {k : ℕ} (hk : 2 ≤ k)
  (hcount : (characterConductor χ.character).primeFactors.card ≤ 2 ^ k - 1)
  (hw : width χ.character = k)

include hk hcount hw in
theorem actual_local_card_two
    {p : ℕ} (hp : p ∈ (characterConductor χ.character).primeFactors) :
    Nat.card (localGroup χ.field p) = 2 := by
  classical
  obtain ⟨U, hU, hdim⟩ := actual_local_involution_subspace χ hk hcount hw
  let T := {p : ℕ // p ∈ (characterConductor χ.character).primeFactors}
  let u : T → U := fun q => ⟨localInvolutionVector χ hk hcount hw q,
    (hU _).mpr (Or.inl (mem_localInvolutionVectors χ hk hcount hw q))⟩
  have hzero : ∀ q ∈ (Finset.univ : Finset T), u q ≠ 0 := by
    intro q _ heq
    exact localInvolutionVector_ne_zero χ hk hcount hw q (congrArg Subtype.val heq)
  have hinj : Set.InjOn u (Finset.univ : Finset T) := by
    intro q _ r _ heq
    exact localInvolutionVector_injective χ hk hcount hw (congrArg Subtype.val heq)
  have hmem : ∀ q ∈ (Finset.univ : Finset T),
      ((u q).val.toMul : χ.field ≃ₐ[ℚ] χ.field) ∈ localGroup χ.field q.val := by
    intro q _
    exact localInvolutionVector_mem χ hk hcount hw q
  have hcyc : ∀ q ∈ (Finset.univ : Finset T), IsCyclic (localGroup χ.field q.val) := by
    intro q _
    exact localGroup_isCyclic χ.hasCyclotomicConductor
      (Nat.prime_of_mem_primeFactors q.property) (Nat.dvd_of_mem_primeFactors q.property)
  have hne : ∀ q ∈ (Finset.univ : Finset T), localGroup χ.field q.val ≠ ⊥ := by
    intro q _
    exact localGroup_ne_bot χ.hasCyclotomicConductor
      (Nat.prime_of_mem_primeFactors q.property) (Nat.dvd_of_mem_primeFactors q.property)
  have hno : ¬ ∃ η : Fin (Module.finrank (ZMod 2) U - 1) →
      (χ.field ≃ₐ[ℚ] χ.field) →* ℂˣ,
      ∀ q ∈ (Finset.univ : Finset T), ∃ i, η i ∉ annihilator (localGroup χ.field q.val) := by
    rw [hdim]
    rintro ⟨η, hη⟩
    exact no_short_dual_cover χ (by omega) hw
      ⟨η, fun q hq => hη ⟨q, hq⟩ (Finset.mem_univ _)⟩
  have htwo := local_card_eq_two_of_no_cover (Finset.univ : Finset T)
    (fun q => localGroup χ.field q.val) U u hzero hinj hmem hcyc hne
    (hdim.symm ▸ hk) hno
  exact htwo ⟨p, hp⟩ (Finset.mem_univ _)

theorem actual_local_eq_zpowers_vector
    (p : {p : ℕ // p ∈ (characterConductor χ.character).primeFactors}) :
    localGroup χ.field p.val = Subgroup.zpowers
      ((localInvolutionVector χ hk hcount hw p).toMul : χ.field ≃ₐ[ℚ] χ.field) := by
  let z := ((localInvolutionVector χ hk hcount hw p).toMul : χ.field ≃ₐ[ℚ] χ.field)
  have hz : z ≠ 1 := by
    intro h
    apply localInvolutionVector_ne_zero χ hk hcount hw p
    exact Additive.toMul.injective (Subtype.ext h)
  have hgt : 1 < Nat.card (Subgroup.zpowers z) :=
    (Subgroup.one_lt_card_iff_ne_bot _).mpr (Subgroup.zpowers_ne_bot.mpr hz)
  apply Eq.symm
  apply Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le_of_mem (localInvolutionVector_mem χ hk hcount hw p))
  rw [actual_local_card_two χ hk hcount hw p.property]
  change 2 ≤ Nat.card (Subgroup.zpowers z)
  exact hgt

theorem localGroup_le_spaceSubgroup
    (U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ))
    (hU : ∀ v, v ∈ U ↔ v ∈ localInvolutionVectors χ hk hcount hw ∨ v = 0)
    {p : ℕ} (hp : p ∈ (characterConductor χ.character).primeFactors) :
    localGroup χ.field p ≤ spaceSubgroup U := by
  rw [actual_local_eq_zpowers_vector χ hk hcount hw ⟨p, hp⟩]
  apply Subgroup.zpowers_le_of_mem
  apply (mem_spaceSubgroup_iff U _).mpr
  exact ⟨⟨localInvolutionVector χ hk hcount hw ⟨p, hp⟩,
    (hU _).mpr (Or.inl (mem_localInvolutionVectors χ hk hcount hw ⟨p, hp⟩))⟩, rfl⟩

theorem actual_local_pattern_on_subspace
    (U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ))
    (hU : ∀ v, v ∈ U ↔ v ∈ localInvolutionVectors χ hk hcount hw ∨ v = 0) :
    ∀ v : U, v ≠ 0 → ∃ p ∈ (characterConductor χ.character).primeFactors,
      localGroup χ.field p = Subgroup.zpowers (spaceInclusion U (Multiplicative.ofAdd v)) := by
  classical
  intro v hv
  have hv0 : v.val ≠ 0 := fun h => hv (Subtype.ext h)
  have hvm := ((hU v.val).mp v.property).resolve_right hv0
  obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hvm
  refine ⟨p.val, p.property, ?_⟩
  rw [actual_local_eq_zpowers_vector χ hk hcount hw p, heq]
  rfl

/-- One and the same subspace realizes every local group and every nonzero line. -/
theorem actual_local_binary_configuration :
    ∃ U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ),
      Module.finrank (ZMod 2) U = k ∧
      (∀ v, v ∈ U ↔ v ∈ localInvolutionVectors χ hk hcount hw ∨ v = 0) ∧
      (∀ p ∈ (characterConductor χ.character).primeFactors,
        localGroup χ.field p ≤ spaceSubgroup U) ∧
      (∀ v : U, v ≠ 0 → ∃ p ∈ (characterConductor χ.character).primeFactors,
        localGroup χ.field p = Subgroup.zpowers (spaceInclusion U (Multiplicative.ofAdd v))) := by
  obtain ⟨U, hU, hdim⟩ := actual_local_involution_subspace χ hk hcount hw
  exact ⟨U, hdim, hU, fun p hp => localGroup_le_spaceSubgroup χ hk hcount hw U hU hp,
    actual_local_pattern_on_subspace χ hk hcount hw U hU⟩

end Feit.ConductorWidthTrace
