import Feit.ConductorWidthAction
import Feit.ConductorWidthObstruction
import Mathlib.Algebra.Group.Action.Pi

/-! # The actual orbit condition forces the lower width bound

Every nonzero vector in the binary space generates an actual local Galois
group. A short tuple of orbits of size at most two then has a common
nonzero fixing vector and cannot recover the original conductor.
-/

noncomputable section
namespace Feit.ConductorWidthTrace
open ConductorWidth

variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V]

theorem finrank_le_width_of_binary_orbits
    (h : Multiplicative V →* (χ.field ≃ₐ[ℚ] χ.field))
    (hpattern : ∀ v : V, v ≠ 0 →
      ∃ p ∈ (characterConductor χ.character).primeFactors,
        localGroup χ.field p = Subgroup.zpowers (h (Multiplicative.ofAdd v))) :
    letI := galoisAddAction h
    (∀ g : G, Nat.card (AddAction.orbit V (ConductorWidthGalois.value χ g)) ≤ 2) →
      Module.finrank (ZMod 2) V ≤ width χ.character := by
  letI := galoisAddAction h
  intro horbit
  apply le_width_of_local_fixed_obstructions χ
  intro n hn g
  obtain ⟨v, hv, hfix⟩ := Code.exists_nonzero_fixing_tuple
    (fun i => ConductorWidthGalois.value χ (g i)) hn (fun i => horbit (g i))
  obtain ⟨p, hp, hgroup⟩ := hpattern v hv
  refine ⟨p, Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp, ?_⟩
  intro σ hσ i
  have hvfix : h (Multiplicative.ofAdd v) ∈
      MulAction.stabilizer (χ.field ≃ₐ[ℚ] χ.field) (ConductorWidthGalois.value χ (g i)) :=
    hfix i
  have hall := Subgroup.zpowers_le_of_mem hvfix
  rw [hgroup] at hσ
  exact hall hσ

theorem finrank_le_cyclicWidth_of_binary_orbits
    (h : Multiplicative V →* (χ.field ≃ₐ[ℚ] χ.field))
    (hpattern : ∀ v : V, v ≠ 0 →
      ∃ p ∈ (characterConductor χ.character).primeFactors,
        localGroup χ.field p = Subgroup.zpowers (h (Multiplicative.ofAdd v))) :
    letI := galoisAddAction h
    (∀ g : G, Nat.card (AddAction.orbit V
      (fun j : ℤ => ConductorWidthGalois.value χ (g ^ j))) ≤ 2) →
      Module.finrank (ZMod 2) V ≤ cyclicWidth χ.character := by
  letI := galoisAddAction h
  intro horbit
  apply le_cyclicWidth_of_local_fixed_obstructions χ
  intro n hn g
  obtain ⟨v, hv, hfix⟩ := Code.exists_nonzero_fixing_tuple
    (fun i => fun j : ℤ => ConductorWidthGalois.value χ (g i ^ j)) hn
    (fun i => horbit (g i))
  obtain ⟨p, hp, hgroup⟩ := hpattern v hv
  refine ⟨p, Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp, ?_⟩
  intro σ hσ i j
  have hvfix : h (Multiplicative.ofAdd v) ∈
      MulAction.stabilizer (χ.field ≃ₐ[ℚ] χ.field) (ConductorWidthGalois.value χ (g i ^ j)) :=
    congrFun (hfix i) j
  have hall := Subgroup.zpowers_le_of_mem hvfix
  rw [hgroup] at hσ
  exact hall hσ

end Feit.ConductorWidthTrace
