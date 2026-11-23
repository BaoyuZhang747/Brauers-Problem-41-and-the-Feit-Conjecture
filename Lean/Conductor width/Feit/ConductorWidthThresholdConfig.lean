import Feit.ConductorWidthLocalOrder
import Feit.ConductorWidthTraceUniversal

/-! The literal binary configuration in the threshold theorem: the primes
index every nonzero vector exactly once, in the original Galois group. -/
noncomputable section
namespace Feit.ConductorWidthTrace
open ConductorWidth
open scoped IsMulCommutative

variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)
attribute [local instance] characterFieldFinite characterFieldAbelian

def BinaryLocalConfiguration (k : ℕ)
    (U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ)) : Prop :=
  Module.finrank (ZMod 2) U = k ∧
  (∀ p ∈ (characterConductor χ.character).primeFactors,
    Nat.card (localGroup χ.field p) = 2) ∧
  ∃ e : {p : ℕ // p ∈ (characterConductor χ.character).primeFactors} ≃
      {v : U // v ≠ 0},
    ∀ p, localGroup χ.field p.val =
      Subgroup.zpowers (spaceInclusion U (Multiplicative.ofAdd (e p).val))

theorem BinaryLocalConfiguration.contains {k : ℕ}
    {U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ)}
    (h : BinaryLocalConfiguration χ k U) :
    ∀ p ∈ (characterConductor χ.character).primeFactors,
      localGroup χ.field p ≤ spaceSubgroup U := by
  obtain ⟨_, _, e, he⟩ := h
  intro p hp
  rw [he ⟨p, hp⟩]
  exact Subgroup.zpowers_le_of_mem ⟨Multiplicative.ofAdd (e ⟨p, hp⟩).val, rfl⟩

theorem BinaryLocalConfiguration.pattern {k : ℕ}
    {U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ)}
    (h : BinaryLocalConfiguration χ k U) :
    ∀ v : U, v ≠ 0 → ∃ p ∈ (characterConductor χ.character).primeFactors,
      localGroup χ.field p = Subgroup.zpowers (spaceInclusion U (Multiplicative.ofAdd v)) := by
  obtain ⟨_, _, e, he⟩ := h
  intro v hv
  obtain ⟨p, hp⟩ := e.surjective ⟨v, hv⟩
  refine ⟨p.val, p.property, ?_⟩
  simpa only [hp] using he p

theorem width_le_threshold {k : ℕ}
    (hcount : (characterConductor χ.character).primeFactors.card = 2 ^ k - 1) :
    width χ.character ≤ k := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h := width_le_log2 χ
  rw [hcount, Nat.sub_add_cancel hpos, Nat.log2_eq_log_two, Nat.log_pow (by decide)] at h
  exact h

end Feit.ConductorWidthTrace
