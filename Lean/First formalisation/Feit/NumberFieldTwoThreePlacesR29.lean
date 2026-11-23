import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Tactic.NormNum

/-! The exact excluded places above three are finite. An actual dyadic place
lies outside that set. These native arithmetic deductions apply directly to
the canonical base field used by the original G2 local-global construction. -/
noncomputable section
namespace Feit.NumberFieldTwoThreePlacesR29
open NumberField IsDedekindDomain

variable (K : Type*) [Field K] [NumberField K]

theorem places_above_three_finite :
    {v : HeightOneSpectrum (𝓞 K) |
      v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})}.Finite := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI : (Ideal.span {(3 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 3
  have h := Set.Finite.preimage HeightOneSpectrum.asIdeal_injective.injOn
    (IsDedekindDomain.primesOver_finite (Ideal.span {(3 : ℤ)}) (𝓞 K))
  apply h.subset
  intro v hv
  exact ⟨v.isPrime, hv⟩

theorem exists_dyadic_not_three :
    ∃ v : HeightOneSpectrum (𝓞 K),
      v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) ∧
      ¬v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  letI : (Ideal.span {(2 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  obtain ⟨P, hP, hP2⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 K) (Ideal.span {(2 : ℤ)})
  letI := hP
  letI := hP2
  have hp0 : Ideal.span {(2 : ℤ)} ≠ ⊥ := by simp
  let v : HeightOneSpectrum (𝓞 K) :=
    ⟨P, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P⟩
  refine ⟨v, hP2, ?_⟩
  intro hP3
  letI : P.LiesOver (Ideal.span {(3 : ℤ)}) := hP3
  have h23 : Ideal.span {(2 : ℤ)} = Ideal.span {(3 : ℤ)} :=
    (Ideal.over_def P (Ideal.span {(2 : ℤ)})).trans
      (Ideal.over_def P (Ideal.span {(3 : ℤ)})).symm
  have hmem : (2 : ℤ) ∈ Ideal.span {(3 : ℤ)} := by
    rw [← h23]
    exact Ideal.subset_span (by simp)
  norm_num [Ideal.mem_span_singleton] at hmem

end Feit.NumberFieldTwoThreePlacesR29
