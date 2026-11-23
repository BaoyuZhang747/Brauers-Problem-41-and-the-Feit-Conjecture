import Feit.CyclotomicLocalKummer

/-! Compatible local coefficient setups exist from the explicit published
completion input. Choices here contain only fields, primes, and embeddings;
no local or global character solution is chosen or assumed. -/

noncomputable section
namespace Feit.CyclotomicLocalKummer.LocalModel

open NumberField IsDedekindDomain

universe u
variable {K E : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E]

def ofCompletion {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (D : FinitePlaceGalois.CompletionData K E v w) : LocalModel K E v := by
  letI : Algebra (v.adicCompletion K) (w.adicCompletion E) := D.completionMap.toAlgebra
  letI := D.completionTower
  letI := D.completionContinuousSMul
  exact {
    place := w
    liesOver := hw
    completion := D
    closure := AlgebraicClosure (w.adicCompletion E)
    embedding := IsScalarTower.toAlgHom (v.adicCompletion K) (w.adicCompletion E)
      (AlgebraicClosure (w.adicCompletion E)) }

theorem nonempty_of_completionInput [IsGalois K E]
    (hcompletion : FinitePlaceGalois.CompletionInput K E)
    (v : HeightOneSpectrum (𝓞 K)) : Nonempty (LocalModel K E v) := by
  obtain ⟨P, hP, hPv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 E) v.asIdeal
  let := hP
  let := hPv
  let w : HeightOneSpectrum (𝓞 E) :=
    ⟨P, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  obtain ⟨D⟩ := hcompletion inferInstance v w hPv
  exact ⟨ofCompletion hPv D⟩

def chooseModels [IsGalois K E]
    (hcompletion : FinitePlaceGalois.CompletionInput K E) :
    ∀ v : HeightOneSpectrum (𝓞 K), LocalModel K E v :=
  fun v => Classical.choice (nonempty_of_completionInput hcompletion v)

end Feit.CyclotomicLocalKummer.LocalModel
