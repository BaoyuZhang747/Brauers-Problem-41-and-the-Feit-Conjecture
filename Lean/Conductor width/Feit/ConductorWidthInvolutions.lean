import Feit.ConductorWidthFieldsCyclic
import Feit.ConductorWidthLocalTwo
import Mathlib.Algebra.Module.ZMod

/-! Actual involutions in the local Galois groups and their binary vector space.
The local involutions are selected from the proved nontrivial cyclic 2-groups;
neither their existence nor the vector space is an external input. -/

noncomputable section
namespace Feit.ConductorWidth

section Cyclic
variable {A : Type*} [Group A] [Finite A] [IsCyclic A] [Nontrivial A]

theorem existsUnique_involution (hA : IsPGroup 2 A) :
    ∃! z : A, z ≠ 1 ∧ z ^ 2 = 1 := by
  classical
  letI := Fintype.ofFinite A
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := hA.exists_card_eq
  have hn0 : n ≠ 0 := by
    intro h
    have hc := Finite.one_lt_card (α := A)
    have hc1 : Nat.card A = 1 := hn.trans (by rw [h]; rfl)
    omega
  have hdiv : 2 ∣ Nat.card A := by
    rw [hn]
    exact dvd_pow_self 2 hn0
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := A) 2 hdiv
  have hz1 : z ≠ 1 := by intro h; simp [h] at hz
  have hz2 : z ^ 2 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
  refine ⟨z, ⟨hz1, hz2⟩, ?_⟩
  intro y hy
  let roots : Finset A := Finset.univ.filter (fun a => a ^ 2 = 1)
  have hsub : ({1, z} : Finset A) ⊆ roots := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [roots, hz2]
  have hcard : roots.card ≤ ({1, z} : Finset A).card := by
    have hc := IsCyclic.card_pow_eq_one_le (α := A) (n := 2) (by omega)
    simpa [roots, hz1, Ne.symm hz1] using hc
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hym : y ∈ ({1, z} : Finset A) := by
    rw [heq]
    simp [roots, hy.2]
  simpa [hy.1] using hym

end Cyclic

section BinarySpace
variable (A : Type*) [CommGroup A]

/-- The subgroup of the original ambient group consisting of elements of square one. -/
def twoTorsion : Subgroup A where
  carrier := {a | a ^ 2 = 1}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb; simp only [Set.mem_setOf_eq] at *; rw [mul_pow, ha, hb, one_mul]
  inv_mem' := by intro a ha; simp only [Set.mem_setOf_eq] at *; rw [inv_pow, ha, inv_one]

@[simp] theorem mem_twoTorsion (a : A) : a ∈ twoTorsion A ↔ a ^ 2 = 1 := Iff.rfl

/-- The canonical binary vector space of actual involutions, including the identity. -/
abbrev TwoTorsionSpace := Additive (twoTorsion A)

instance twoTorsionSpaceModule : Module (ZMod 2) (TwoTorsionSpace A) :=
  AddCommGroup.zmodModule fun x => by
    apply Additive.toMul.injective
    apply Subtype.ext
    change (x.toMul : A) ^ 2 = 1
    exact x.toMul.property

variable {A} [Finite A] (H : Subgroup A) [IsCyclic H]

theorem existsUnique_local_involution (hH : H ≠ ⊥) (h2 : IsPGroup 2 H) :
    ∃! z : A, z ∈ H ∧ z ≠ 1 ∧ z ^ 2 = 1 := by
  letI : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr hH
  obtain ⟨z, hz, hu⟩ := existsUnique_involution h2
  refine ⟨z, ⟨z.property, ?_, ?_⟩, ?_⟩
  · intro h; exact hz.1 (Subtype.ext h)
  · exact congrArg Subtype.val hz.2
  · intro y hy
    have heq : (⟨y, hy.1⟩ : H) = z := hu ⟨y, hy.1⟩
      ⟨fun h => hy.2.1 (congrArg Subtype.val h), Subtype.ext hy.2.2⟩
    exact congrArg Subtype.val heq

def localInvolution (hH : H ≠ ⊥) (h2 : IsPGroup 2 H) : TwoTorsionSpace A :=
  Additive.ofMul ⟨(existsUnique_local_involution H hH h2).choose,
    (existsUnique_local_involution H hH h2).choose_spec.1.2.2⟩

theorem localInvolution_mem (hH : H ≠ ⊥) (h2 : IsPGroup 2 H) :
    ((localInvolution H hH h2).toMul : A) ∈ H :=
  (existsUnique_local_involution H hH h2).choose_spec.1.1

theorem localInvolution_ne_zero (hH : H ≠ ⊥) (h2 : IsPGroup 2 H) :
    localInvolution H hH h2 ≠ 0 := by
  intro h
  exact (existsUnique_local_involution H hH h2).choose_spec.1.2.1
    (congrArg (fun x : TwoTorsionSpace A => (x.toMul : A)) h)

theorem localInvolution_unique (hH : H ≠ ⊥) (h2 : IsPGroup 2 H)
    {z : A} (hzH : z ∈ H) (hz1 : z ≠ 1) (hz2 : z ^ 2 = 1) :
    z = ((localInvolution H hH h2).toMul : A) :=
  (existsUnique_local_involution H hH h2).choose_spec.2 z ⟨hzH, hz1, hz2⟩

end BinarySpace

end Feit.ConductorWidth

namespace Feit.ConductorWidthTrace
open ConductorWidth
open scoped IsMulCommutative

theorem actual_local_unique_involution
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)
    {k : ℕ} (hk : 2 ≤ k)
    (hcount : (characterConductor χ.character).primeFactors.card ≤ 2 ^ k - 1)
    (hw : width χ.character = k)
    {p : ℕ} (hp : p ∈ (characterConductor χ.character).primeFactors) :
    ∃! z : χ.field ≃ₐ[ℚ] χ.field,
      z ∈ localGroup χ.field p ∧ z ≠ 1 ∧ z ^ 2 = 1 := by
  letI := field_finiteDimensional χ.hasCyclotomicConductor
  letI := field_isAbelianGalois χ.hasCyclotomicConductor
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpc := Nat.dvd_of_mem_primeFactors hp
  letI := localGroup_isCyclic χ.hasCyclotomicConductor hp' hpc
  exact existsUnique_local_involution (localGroup χ.field p)
    (localGroup_ne_bot χ.hasCyclotomicConductor hp' hpc)
    (local_is_two_group χ hk hcount hw hp)

end Feit.ConductorWidthTrace
