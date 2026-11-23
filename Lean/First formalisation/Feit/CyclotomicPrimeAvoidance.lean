import Feit.CyclotomicPrimeDecomposition
import Feit.FinitePlaceGalois

/-! Prime coverage outside an actual finite set of finite places of the
intermediate number field, using the proved cyclotomic Dirichlet calculation. -/

noncomputable section
namespace Feit.CyclotomicPrimeDecomposition

open NumberField IsDedekindDomain MulAction
open scoped Pointwise

variable (n : ℕ) [NeZero n] (E : Type*) [Field E] [NumberField E]
  [IsCyclotomicExtension {n} ℚ E]

theorem exists_relative_decomposition_avoiding
    (K : IntermediateField ℚ E) (σ : K.fixingSubgroup)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (p : ℕ) (P : Ideal (𝓞 E)), p.Prime ∧ p.Coprime n ∧
      P.IsMaximal ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
      σ.val ∈ stabilizer (E ≃ₐ[ℚ] E) P ∧
      stabilizer (E ≃ₐ[ℚ] E) P ≤ K.fixingSubgroup ∧
      ∀ v ∈ S, P.under (𝓞 K) ≠ v.asIdeal := by
  classical
  let bound := S.sup (fun v => (v.asIdeal.under ℤ).absNorm)
  obtain ⟨p, P, hpb, hp, hpn, hP, hPo, hσ, hD⟩ :=
    exists_relative_decomposition n E K σ bound
  refine ⟨p, P, hp, hpn, hP, hPo, hσ, hD, ?_⟩
  let := hPo
  intro v hv heq
  have hnorm : (v.asIdeal.under ℤ).absNorm = p := by
    rw [← heq, Ideal.under_under, ← Ideal.over_def P (Ideal.span {(p : ℤ)})]
    simp
  have hle : (v.asIdeal.under ℤ).absNorm ≤ bound :=
    Finset.le_sup (f := fun v => (v.asIdeal.under ℤ).absNorm) hv
  exact (Nat.not_le_of_lt hpb) (hnorm ▸ hle)

end Feit.CyclotomicPrimeDecomposition
