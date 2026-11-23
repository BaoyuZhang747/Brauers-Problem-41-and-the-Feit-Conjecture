import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! The cyclotomic prime-coverage step needed in `exc:local-global-extension`.
Dirichlet's theorem and the actual cyclotomic decomposition-group calculation
produce primes with prescribed generator, outside any finite rational bound.
No Chebotarev or character-return conclusion is an input. -/

noncomputable section
namespace Feit.CyclotomicPrimeDecomposition

open NumberField IsCyclotomicExtension.Rat MulAction
open scoped Pointwise

variable (n : ℕ) [NeZero n] (E : Type*) [Field E] [NumberField E]
  [IsCyclotomicExtension {n} ℚ E]

theorem exists_prime_with_decomposition_generator (σ : E ≃ₐ[ℚ] E) (bound : ℕ) :
    ∃ p : ℕ, bound < p ∧ p.Prime ∧ ∃ hpn : p.Coprime n,
      ∀ (P : Ideal (𝓞 E)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})],
        stabilizer (E ≃ₐ[ℚ] E) P = Subgroup.zpowers σ := by
  let e := galEquivZMod n E
  obtain ⟨p, hpb, hp, hpe⟩ := Nat.forall_exists_prime_gt_and_eq_mod (e σ).isUnit bound
  have hpn : p.Coprime n := (ZMod.isUnit_iff_coprime p n).mp (hpe.symm ▸ (e σ).isUnit)
  refine ⟨p, hpb, hp, hpn, ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  intro P hP hPo
  have he : ZMod.unitOfCoprime p hpn = e σ := by
    apply Units.ext
    exact hpe
  apply e.mapSubgroup.injective
  rw [galEquivZMod_stabilizer n E p P hpn, he, MulEquiv.mapSubgroup_apply,
    MonoidHom.map_zpowers]
  rfl

theorem exists_prime_ideal_with_generator (σ : E ≃ₐ[ℚ] E) (bound : ℕ) :
    ∃ (p : ℕ) (P : Ideal (𝓞 E)), bound < p ∧ p.Prime ∧ p.Coprime n ∧
      P.IsMaximal ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
      stabilizer (E ≃ₐ[ℚ] E) P = Subgroup.zpowers σ := by
  obtain ⟨p, hpb, hp, hpn, hD⟩ := exists_prime_with_decomposition_generator n E σ bound
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP, hPo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 E) (Ideal.span {(p : ℤ)})
  exact ⟨p, P, hpb, hp, hpn, hP, hPo, @hD P hP hPo⟩

/-- Since the prescribed automorphism fixes K, the selected rational
decomposition group lies entirely in the relative Galois subgroup. -/
theorem exists_relative_decomposition (K : IntermediateField ℚ E)
    (σ : K.fixingSubgroup) (bound : ℕ) :
    ∃ (p : ℕ) (P : Ideal (𝓞 E)), bound < p ∧ p.Prime ∧ p.Coprime n ∧
      P.IsMaximal ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
      σ.val ∈ stabilizer (E ≃ₐ[ℚ] E) P ∧
      stabilizer (E ≃ₐ[ℚ] E) P ≤ K.fixingSubgroup := by
  obtain ⟨p, P, hpb, hp, hpn, hP, hPo, hD⟩ :=
    exists_prime_ideal_with_generator n E σ.val bound
  refine ⟨p, P, hpb, hp, hpn, hP, hPo, ?_, ?_⟩
  · rw [hD]
    exact Subgroup.mem_zpowers σ.val
  · rw [hD]
    exact Subgroup.zpowers_le.mpr σ.property

end Feit.CyclotomicPrimeDecomposition
