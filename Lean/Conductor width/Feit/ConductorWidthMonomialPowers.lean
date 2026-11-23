import Feit.ConductorWidthMonomialValues
import Feit.ConductorWidthBasic

/-! # Cyclic restrictions retain one binary support

The argument uses the actual normal-form multiplication. A choice of a
normal form suffices: uniqueness of its label is not needed. Every power
has either the original binary label or the zero label. Thus all values
on that cyclic subgroup lie in one explicitly generated quadratic field.
-/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators Function

theorem normalForm_pow (m : ℕ) [NeZero m] {S : Type*} [Group S]
    (signsHom : S →* (UnitIndex m →* QuadraticSigns)) (ε : QuadraticSigns)
    (j : ZMod m) (s : S) (b : UnitIndex m) (n : ℕ) :
    ∃ εn jn, normalForm m signsHom ε j s b ^ n =
      normalForm m signsHom εn jn (s ^ n) (b ^ n) := by
  induction n with
  | zero => exact ⟨1, 0, by simp only [pow_zero, normalForm_one]⟩
  | succ n ih =>
    obtain ⟨εn, jn, hn⟩ := ih
    refine ⟨εn * ε * signsHom (s ^ n) b, jn * (b : ZMod m) + j, ?_⟩
    rw [pow_succ, hn, normalForm_mul, pow_succ, pow_succ]

theorem binaryLabel_pow {I : Type*} (B : Submodule Code.F₂ (I → Code.F₂))
    (s : Multiplicative B) (n : ℕ) : s ^ n = 1 ∨ s ^ n = s := by
  have hs : s ^ 2 = 1 := by
    rw [pow_two]
    apply Multiplicative.toAdd.injective
    change s.toAdd + s.toAdd = 0
    apply Subtype.ext
    funext i
    change ((s.toAdd : I → Code.F₂) i) + ((s.toAdd : I → Code.F₂) i) = 0
    rw [← two_mul]
    have htwo : (2 : Code.F₂) = 0 := by decide
    rw [htwo, zero_mul]
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hn with hn | hn
  · left; rw [pow_eq_pow_mod n hs, hn, pow_zero]
  · right; rw [pow_eq_pow_mod n hs, hn, pow_one]

variable {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ)
  [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
  (hcop : Pairwise (Nat.Coprime on p)) (B : Submodule Code.F₂ (I → Code.F₂))

theorem normal_character_value_rational (hodd : ∀ i, p i ≠ 2)
    (ε : QuadraticSigns) (j : ZMod (∏ i, p i)) (s : Multiplicative B)
    (b : (ZMod (∏ i, p i))ˣ) :
    ∃ r : ℚ, (representation (regularAction (UnitIndex (∏ i, p i)))
      (coefficient (∏ i, p i))).character
        (normalForm (∏ i, p i) (codeSigns p (fun _ => Fact.out)
          (fun i => Finset.dvd_prod_of_mem p (Finset.mem_univ i)) B) ε j s b) =
      (r : ℂ) * binaryProduct (gaussFactor p hcop) (s.toAdd : I → Code.F₂) := by
  rw [codeNormalForm_character p hcop B]
  by_cases hb : b = 1
  · rw [if_pos hb, localTraceFactors_product p hodd (gaussAddChar p hcop)
      (gaussAddChar_primitive p hcop)]
    obtain ⟨rε, _, hε⟩ := quadraticSign_rational ε
    refine ⟨rε * ∏ i, localRationalFactor (p i) ((s.toAdd : I → Code.F₂) i)
      (ZMod.prodEquivPi p hcop j i), ?_⟩
    simp only [Rat.cast_mul, hε, mul_assoc]
    rfl
  · exact ⟨0, by simp [hb]⟩

theorem powers_values_in_one_code_field (hodd : ∀ i, p i ≠ 2)
    (g : primeCodeGroup p B) :
    ∃ s : Multiplicative B, ∀ n : ℕ, primeCodeCharacter p B (g ^ n) ∈
      IntermediateField.adjoin ℚ {binaryProduct (gaussFactor p hcop) (s.toAdd : I → Code.F₂)} := by
  obtain ⟨ε, j, s, b, hg⟩ := codeGroup_normalForm (∏ i, p i) p
    (fun _ => Fact.out) (fun i => Finset.dvd_prod_of_mem p (Finset.mem_univ i)) B g
  refine ⟨s, fun n => ?_⟩
  obtain ⟨εn, jn, hn⟩ := normalForm_pow (∏ i, p i) _ ε j s b n
  have hgn : ((g ^ n : primeCodeGroup p B) : Ambient (∏ i, p i)) =
      normalForm (∏ i, p i) (codeSigns p (fun _ => Fact.out)
        (fun i => Finset.dvd_prod_of_mem p (Finset.mem_univ i)) B) εn jn (s ^ n) (b ^ n) :=
    (congrArg (fun x : Ambient (∏ i, p i) => x ^ n) hg).trans hn
  change (representation (regularAction (UnitIndex (∏ i, p i)))
    (coefficient (∏ i, p i))).character ((g ^ n : primeCodeGroup p B) : Ambient (∏ i, p i)) ∈ _
  rw [hgn]
  obtain ⟨r, hr⟩ := normal_character_value_rational p hcop B hodd εn jn (s ^ n) (b ^ n)
  rw [hr]
  rcases binaryLabel_pow B s n with hs | hs
  · rw [hs]
    simpa [binaryProduct] using
      (IntermediateField.adjoin ℚ {binaryProduct (gaussFactor p hcop)
        (s.toAdd : I → Code.F₂)}).algebraMap_mem r
  · rw [hs]
    apply mul_mem
    · exact (IntermediateField.adjoin ℚ {binaryProduct (gaussFactor p hcop)
        (s.toAdd : I → Code.F₂)}).algebraMap_mem r
    · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)

theorem cyclicValueField_le_of_pow_mem {G : Type*} [Group G] [Finite G]
    (f : G → ℂ) (g : G) (E : IntermediateField ℚ ℂ)
    (h : ∀ n : ℕ, f (g ^ n) ∈ E) : cyclicValueField f g ≤ E := by
  apply characterField_le_iff.mpr
  intro z
  have hz : g ^ z ∈ Subgroup.zpowers g := ⟨z, rfl⟩
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp
    ((isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr hz)
  rw [← hn]
  exact h n

theorem cyclic_values_in_one_code_field (hodd : ∀ i, p i ≠ 2) (g : primeCodeGroup p B) :
    ∃ s : Multiplicative B, cyclicValueField (primeCodeCharacter p B) g ≤
      IntermediateField.adjoin ℚ {binaryProduct (gaussFactor p hcop) (s.toAdd : I → Code.F₂)} := by
  obtain ⟨s, hs⟩ := powers_values_in_one_code_field p hcop B hodd g
  exact ⟨s, cyclicValueField_le_of_pow_mem _ g _ hs⟩

end Feit.ConductorWidth.Monomial
