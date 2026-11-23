import Feit.ConductorWidthCodeSimplex
import Feit.ConductorWidthTraceSupport
import Feit.ConductorWidthUnitaryGroup
import Mathlib.Tactic.FinCases

/-! Literal finite examples in ex:1407 and ex:seven. All finite computations
below are kernel-reduced proofs, with the actual displayed coordinate maps.
This file certifies the codes and prime data; the actual group characters
are instantiated separately from the unconditional main construction. -/

noncomputable section
open scoped BigOperators
namespace Feit.ConductorWidth.Examples
open Code ConductorWidthUnitary

private abbrev coordinate {n : ℕ} (i : Fin n) : (Fin n → F₂) →ₗ[F₂] F₂ := LinearMap.proj i

def encode2 : (Fin 2 → F₂) →ₗ[F₂] (Fin 3 → F₂) :=
  LinearMap.pi ![coordinate (n := 2) 0, coordinate (n := 2) 1, coordinate (n := 2) 0 + coordinate (n := 2) 1]

def encode3 : (Fin 3 → F₂) →ₗ[F₂] (Fin 7 → F₂) :=
  LinearMap.pi ![coordinate (n := 3) 2, coordinate (n := 3) 1, coordinate (n := 3) 1 + coordinate (n := 3) 2,
    coordinate (n := 3) 0, coordinate (n := 3) 0 + coordinate (n := 3) 2,
    coordinate (n := 3) 0 + coordinate (n := 3) 1,
    coordinate (n := 3) 0 + coordinate (n := 3) 1 + coordinate (n := 3) 2]

def threeCode : Submodule F₂ (Fin 3 → F₂) := LinearMap.range encode2

def sevenCode : Submodule F₂ (Fin 7 → F₂) := LinearMap.range encode3

def primes3 : Fin 3 → ℕ := ![3, 7, 67]

def primes7 : Fin 7 → ℕ := ![3, 7, 19, 31, 43, 67, 79]

theorem primes3_prime (i : Fin 3) : (primes3 i).Prime := by
  decide +revert

theorem primes7_prime (i : Fin 7) : (primes7 i).Prime := by
  decide +revert

theorem primes3_admissible (i : Fin 3) : Admissible (primes3 i) := by
  fin_cases i <;> norm_num [primes3, Admissible]

theorem primes7_admissible (i : Fin 7) : Admissible (primes7 i) := by
  fin_cases i <;> norm_num [primes7, Admissible]

theorem primes3_injective : Function.Injective primes3 := by decide +revert

theorem primes7_injective : Function.Injective primes7 := by decide +revert

theorem primes3_product : (∏ i, primes3 i) = 1407 := by
  norm_num [primes3, Fin.prod_univ_succ]

theorem encode2_injective : Function.Injective encode2 := by
  intro x y h
  funext i
  fin_cases i
  · simpa [encode2] using congrFun h 0
  · simpa [encode2] using congrFun h 1

theorem encode3_injective : Function.Injective encode3 := by
  intro x y h
  funext i
  fin_cases i
  · simpa [encode3] using congrFun h 3
  · simpa [encode3] using congrFun h 1
  · simpa [encode3] using congrFun h 0

theorem threeCode_finrank : Module.finrank F₂ threeCode = 2 := by
  rw [threeCode, LinearMap.finrank_range_of_inj encode2_injective]
  simp

theorem sevenCode_finrank : Module.finrank F₂ sevenCode = 3 := by
  rw [sevenCode, LinearMap.finrank_range_of_inj encode3_injective]
  simp

theorem threeCode_fullSupport : FullSupport threeCode := by
  intro i
  fin_cases i
  · exact ⟨⟨encode2 ![1, 0], _, rfl⟩, by norm_num [encode2]⟩
  · exact ⟨⟨encode2 ![0, 1], _, rfl⟩, by norm_num [encode2]⟩
  · exact ⟨⟨encode2 ![1, 0], _, rfl⟩, by norm_num [encode2]⟩

theorem sevenCode_fullSupport : FullSupport sevenCode := by
  intro i
  fin_cases i
  · exact ⟨⟨encode3 ![0, 0, 1], _, rfl⟩, by decide⟩
  · exact ⟨⟨encode3 ![0, 1, 0], _, rfl⟩, by decide⟩
  · exact ⟨⟨encode3 ![0, 1, 0], _, rfl⟩, by decide⟩
  · exact ⟨⟨encode3 ![1, 0, 0], _, rfl⟩, by decide⟩
  · exact ⟨⟨encode3 ![1, 0, 0], _, rfl⟩, by decide⟩
  · exact ⟨⟨encode3 ![1, 0, 0], _, rfl⟩, by decide⟩
  · exact ⟨⟨encode3 ![1, 0, 0], _, rfl⟩, by decide⟩

theorem encode2_has_zero (x : Fin 2 → F₂) : ∃ i, encode2 x i = 0 := by decide +revert

theorem encode3_pair_misses (x y : Fin 3 → F₂) :
    ∃ i, encode3 x i = 0 ∧ encode3 y i = 0 := by decide +revert

theorem threeCode_not_one : ¬ WordsCover threeCode 1 := by
  rintro ⟨w, hw⟩
  obtain ⟨x, hx⟩ := (w 0).property
  obtain ⟨i, hi⟩ := encode2_has_zero x
  obtain ⟨j, hj⟩ := hw i
  have hj0 : j = 0 := Fin.eq_zero j
  subst j
  exact hj ((congrFun hx i).symm.trans hi)

theorem sevenCode_not_two : ¬ WordsCover sevenCode 2 := by
  rintro ⟨w, hw⟩
  obtain ⟨x, hx⟩ := (w 0).property
  obtain ⟨y, hy⟩ := (w 1).property
  obtain ⟨i, hi, hi'⟩ := encode3_pair_misses x y
  obtain ⟨j, hj⟩ := hw i
  fin_cases j
  · exact hj ((congrFun hx i).symm.trans hi)
  · exact hj ((congrFun hy i).symm.trans hi')

theorem threeCode_width : coveringDimension threeCode = 2 := by
  have hu := coveringDimension_le (B := threeCode) le_rfl threeCode_fullSupport
  rw [threeCode_finrank] at hu
  have hl : ¬ coveringDimension threeCode ≤ 1 := by
    intro h
    exact threeCode_not_one ((wordsCover_iff_width_le threeCode_fullSupport 1).mpr h)
  omega

theorem sevenCode_width : coveringDimension sevenCode = 3 := by
  have hu := coveringDimension_le (B := sevenCode) le_rfl sevenCode_fullSupport
  rw [sevenCode_finrank] at hu
  have hl : ¬ coveringDimension sevenCode ≤ 2 := by
    intro h
    exact sevenCode_not_two ((wordsCover_iff_width_le sevenCode_fullSupport 2).mpr h)
  omega

theorem three_words (x : Fin 2 → F₂) :
    encode2 x = ![0, 0, 0] ∨ encode2 x = ![1, 1, 0] ∨
      encode2 x = ![1, 0, 1] ∨ encode2 x = ![0, 1, 1] := by decide +revert

theorem three_support_products (x : Fin 2 → F₂) :
    supportProduct primes3 (encode2 x) = 1 ∨ supportProduct primes3 (encode2 x) = 21 ∨
      supportProduct primes3 (encode2 x) = 201 ∨ supportProduct primes3 (encode2 x) = 469 := by decide +revert

theorem three_support_range :
    Set.range (fun b : threeCode => supportProduct primes3 b.val) = {1, 21, 201, 469} := by
  ext c
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨x, hx⟩ := b.property
    change supportProduct primes3 b.val ∈ ({1, 21, 201, 469} : Set ℕ)
    rw [← hx]
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using three_support_products x
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨⟨encode2 ![0, 0], _, rfl⟩, by decide +revert⟩
    · exact ⟨⟨encode2 ![1, 1], _, rfl⟩, by decide +revert⟩
    · exact ⟨⟨encode2 ![1, 0], _, rfl⟩, by decide +revert⟩
    · exact ⟨⟨encode2 ![0, 1], _, rfl⟩, by decide +revert⟩

theorem three_pairwise_lcm :
    Nat.lcm 21 201 = 1407 ∧ Nat.lcm 21 469 = 1407 ∧ Nat.lcm 201 469 = 1407 := by decide +revert

theorem seven_nonzero_support (x : Fin 3 → F₂) (hx : x ≠ 0) :
    ((Finset.univ : Finset (Fin 7)).filter (fun i => encode3 x i ≠ 0)).card = 4 := by decide +revert

theorem seven_independent_misses (x y : Fin 3 → F₂) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    ∃! i, encode3 x i = 0 ∧ encode3 y i = 0 := by
  unfold ExistsUnique
  decide +revert

theorem seven_independent_support (x y : Fin 3 → F₂) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    ((Finset.univ : Finset (Fin 7)).filter (fun i => encode3 x i ≠ 0 ∨ encode3 y i ≠ 0)).card = 6 := by decide +revert

theorem seven_basis_covers :
    ∀ i : Fin 7, encode3 ![1, 0, 0] i ≠ 0 ∨ encode3 ![0, 1, 0] i ≠ 0 ∨
      encode3 ![0, 0, 1] i ≠ 0 := by decide +revert

end Feit.ConductorWidth.Examples


