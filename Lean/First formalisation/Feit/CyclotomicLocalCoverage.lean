import Feit.CyclotomicPrimeAvoidance
import Feit.FinitePlaceGaloisTransport

/-! Actual local places and individual local lifts covering each relative
cyclotomic automorphism. Dirichlet coverage is proved; only the separately
reviewed completion/decomposition theorem is supplied as published background.
No character, extension-return, or local-global conclusion is an input. -/

noncomputable section
namespace Feit.CyclotomicPrimeDecomposition

open NumberField IsDedekindDomain MulAction
open scoped Pointwise

variable (n : ℕ) [NeZero n] (E : Type*) [Field E] [NumberField E]
  [hE : IsCyclotomicExtension {n} ℚ E]

include hE

theorem exists_finite_place_avoiding
    (K : IntermediateField ℚ E) (σ : K.fixingSubgroup)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 E)),
      v ∉ S ∧ w.asIdeal.LiesOver v.asIdeal ∧
      IntermediateField.fixingSubgroupEquiv K σ ∈
        FinitePlaceGalois.decompositionGroup K E w := by
  obtain ⟨p, P, hp, hpn, hP, hPo, hσ, hD, hS⟩ :=
    exists_relative_decomposition_avoiding n E K σ S
  let := hP
  let := hPo
  have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    simpa using hp.ne_zero
  have hPn : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
  let w : HeightOneSpectrum (𝓞 E) := ⟨P, inferInstance, hPn⟩
  let v : HeightOneSpectrum (𝓞 K) :=
    ⟨P.under (𝓞 K), inferInstance, Ideal.under_ne_bot (𝓞 K) hPn⟩
  refine ⟨v, w, ?_, ?_, ?_⟩
  · intro hv
    exact hS v hv rfl
  · exact Ideal.over_under P
  · exact hσ

/-- Coverage is independent of which compatible embedding, and hence which
prime above the selected place, is used in the local hypothesis. -/
theorem exists_finite_place_uniform
    (K : IntermediateField ℚ E) (σ : K.fixingSubgroup)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ v : HeightOneSpectrum (𝓞 K), v ∉ S ∧
      ∀ (w : HeightOneSpectrum (𝓞 E)), w.asIdeal.LiesOver v.asIdeal →
        IntermediateField.fixingSubgroupEquiv K σ ∈
          FinitePlaceGalois.decompositionGroup K E w := by
  classical
  let bound := S.sup (fun v => (v.asIdeal.under ℤ).absNorm)
  obtain ⟨p, hpb, hp, hpn, hD⟩ :=
    exists_prime_with_decomposition_generator n E σ.val bound
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP, hPo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 E) (Ideal.span {(p : ℤ)})
  let := hP
  let := hPo
  have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  have hPn : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
  let v : HeightOneSpectrum (𝓞 K) :=
    ⟨P.under (𝓞 K), inferInstance, Ideal.under_ne_bot (𝓞 K) hPn⟩
  have hvp : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    Ideal.under_liesOver_of_liesOver (𝓞 K) P (Ideal.span {(p : ℤ)})
  refine ⟨v, ?_, ?_⟩
  · intro hv
    have hnorm : (v.asIdeal.under ℤ).absNorm = p := by
      change ((P.under (𝓞 K)).under ℤ).absNorm = p
      rw [Ideal.under_under, ← Ideal.over_def P (Ideal.span {(p : ℤ)})]
      simp
    have hle : (v.asIdeal.under ℤ).absNorm ≤ bound :=
      Finset.le_sup (f := fun v => (v.asIdeal.under ℤ).absNorm) hv
    exact (Nat.not_le_of_lt hpb) (hnorm ▸ hle)
  · intro w hw
    let := hw
    let := hvp
    have hwp : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      Ideal.LiesOver.trans w.asIdeal v.asIdeal (Ideal.span {(p : ℤ)})
    let := hwp
    have hmem : σ.val ∈ stabilizer (E ≃ₐ[ℚ] E) w.asIdeal := by
      rw [hD w.asIdeal]
      exact Subgroup.mem_zpowers σ.val
    exact hmem

/-- Every relative automorphism is the restriction of an automorphism of a
genuine local algebraic closure at a place outside the excluded finite set. -/
theorem exists_local_lift_avoiding
    (K : IntermediateField ℚ E) (σ : K.fixingSubgroup)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hcompletion : FinitePlaceGalois.CompletionInput K E) :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 E)),
      v ∉ S ∧ w.asIdeal.LiesOver v.asIdeal ∧
      ∃ (D : FinitePlaceGalois.CompletionData K E v w)
        (τ : FinitePlaceGalois.decompositionGroup K E w),
        τ.val = IntermediateField.fixingSubgroupEquiv K σ ∧
        ∀ x : E, D.absoluteLift τ
            (FinitePlaceGalois.CompletionData.coefficientEmbedding (w := w) x) =
          FinitePlaceGalois.CompletionData.coefficientEmbedding (w := w) (σ.val x) := by
  obtain ⟨v, w, hv, hwv, hσ⟩ := exists_finite_place_avoiding n E K σ S
  have : IsGalois ℚ E := IsCyclotomicExtension.isGalois {n} ℚ E
  obtain ⟨D⟩ := hcompletion inferInstance v w hwv
  let τ : FinitePlaceGalois.decompositionGroup K E w :=
    ⟨IntermediateField.fixingSubgroupEquiv K σ, hσ⟩
  exact ⟨v, w, hv, hwv, D, τ, rfl, fun x => D.absoluteLift_commutes τ x⟩

end Feit.CyclotomicPrimeDecomposition
