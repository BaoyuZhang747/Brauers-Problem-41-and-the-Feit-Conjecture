import Feit.ConductorWidthOddTest
import Feit.ConductorWidthTraceAssembly
import Mathlib.GroupTheory.PGroup

/-! The first threshold-rigidity conclusion for the original character:
all of its local cyclotomic test groups are 2-groups. -/

noncomputable section
namespace Feit.ConductorWidthTrace
open ConductorWidth

variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)

theorem no_short_dual_cover {k : ℕ} (hk : 1 ≤ k) (hw : width χ.character = k) :
    ¬ ∃ η : Fin (k - 1) → ((χ.field ≃ₐ[ℚ] χ.field) →* ℂˣ),
      ∀ p ∈ (characterConductor χ.character).primeFactors,
        ∃ i : Fin (k - 1), η i ∉ annihilator (localGroup χ.field p) := by
  rintro ⟨η, hη⟩
  have hc : ∀ p ∈ (characterConductor χ.character).primeFactors,
      ∃ i : Fin (k - 1), ∃ σ ∈ localGroup χ.field p, η i σ ≠ 1 := by
    intro p hp
    obtain ⟨i, hi⟩ := hη p hp
    exact ⟨i, (not_mem_annihilator (localGroup χ.field p) (η i)).mp hi⟩
  obtain ⟨g, hg⟩ := exists_tuple_of_dual_cover χ η hc
  have h := width_le_of_recovers χ.character g hg
  omega

open scoped IsMulCommutative in
theorem local_prime_divisor_eq_two {k : ℕ} (hk : 2 ≤ k)
    (hcount : (characterConductor χ.character).primeFactors.card ≤ 2 ^ k - 1)
    (hw : width χ.character = k)
    {p : ℕ} (hp : p ∈ (characterConductor χ.character).primeFactors)
    {q : ℕ} (hq : q.Prime) (hqd : q ∣ Nat.card (localGroup χ.field p)) : q = 2 := by
  letI := field_finiteDimensional χ.hasCyclotomicConductor
  letI := field_isAbelianGalois χ.hasCyclotomicConductor
  exact prime_divisor_eq_two_of_no_short_cover
    (characterConductor χ.character).primeFactors (localGroup χ.field)
    (fun r hr => localGroup_ne_bot χ.hasCyclotomicConductor
      (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr))
    hk hcount (no_short_dual_cover χ (by omega) hw) hp hq hqd

theorem local_is_two_group {k : ℕ} (hk : 2 ≤ k)
    (hcount : (characterConductor χ.character).primeFactors.card ≤ 2 ^ k - 1)
    (hw : width χ.character = k)
    {p : ℕ} (hp : p ∈ (characterConductor χ.character).primeFactors) :
    IsPGroup 2 (localGroup χ.field p) := by
  letI := field_finiteDimensional χ.hasCyclotomicConductor
  apply (isPGroup_iff_primeFactors_card_subset (by decide : 2 ≠ 0)).mpr
  intro q hq
  have heq := local_prime_divisor_eq_two χ hk hcount hw hp
    (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  simp [heq, Nat.prime_two]

end Feit.ConductorWidthTrace
