import Feit.CyclotomicLocalCoverage
import Feit.FinitePlaceKummerReturns

/-! Actual local Kummer equations outside finitely many places imply the
pointwise finite cyclotomic equations. Each place has its own fixed compatible
local embedding and its own solution. Prime coverage is uniform in the prime
above that place, so none of those prescribed embeddings is replaced. -/

noncomputable section
namespace Feit.CyclotomicLocalKummer

open NumberField IsDedekindDomain

universe u

/-- A fixed local coefficient setup. All fields and maps are actual; the
completion isomorphism is the separately reviewed published background. -/
structure LocalModel (K E : Type u) [Field K] [NumberField K] [Field E]
    [NumberField E] [Algebra K E] (v : HeightOneSpectrum (𝓞 K)) where
  place : HeightOneSpectrum (𝓞 E)
  liesOver : place.asIdeal.LiesOver v.asIdeal
  completion : FinitePlaceGalois.CompletionData K E v place
  closure : Type u
  [closureField : Field closure]
  [closureAlgebra : Algebra (v.adicCompletion K) closure]
  [closureIsAlgClosure : IsAlgClosure (v.adicCompletion K) closure]
  embedding : letI : Algebra (v.adicCompletion K) (place.adicCompletion E) :=
      completion.completionMap.toAlgebra
    place.adicCompletion E →ₐ[v.adicCompletion K] closure

attribute [instance] LocalModel.closureField LocalModel.closureAlgebra
  LocalModel.closureIsAlgClosure

namespace LocalModel

variable {K E : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] {v : HeightOneSpectrum (𝓞 K)} (M : LocalModel K E v)

def coefficientEmbedding : E →+* M.closure := by
  letI : Algebra (v.adicCompletion K) (M.place.adicCompletion E) :=
    M.completion.completionMap.toAlgebra
  exact M.embedding.toRingHom.comp (algebraMap E (M.place.adicCompletion E))

def LocalReturns {X Y : Type*} (f : X → Y → E) (t : E) (k : Y → ℤ) : Prop :=
  ∃ a : X, ∀ σ : M.closure ≃ₐ[v.adicCompletion K] M.closure, ∀ y : Y,
    σ (M.coefficientEmbedding (f a y)) = M.coefficientEmbedding (f a y) *
      (σ (M.coefficientEmbedding t) / M.coefficientEmbedding t) ^ k y

theorem decomposition_returns {X Y : Type*} (f : X → Y → E) (t : E) (k : Y → ℤ)
    (h : M.LocalReturns f t k) :
    ∃ a : X, ∀ σ : FinitePlaceGalois.decompositionGroup K E M.place, ∀ y : Y,
      σ.val (f a y) = f a y * (σ.val t / t) ^ k y :=
  M.completion.exists_decomposition_returns M.closure M.embedding f t k h

end LocalModel

variable (n : ℕ) [NeZero n] (E : Type u) [Field E] [NumberField E]
  [hE : IsCyclotomicExtension {n} ℚ E]

include hE

/-- The actual arithmetic pointwise step: one local solution at each
non-excluded place gives a possibly different solution for every relative
cyclotomic automorphism. -/
theorem pointwise_returns
    (K : IntermediateField ℚ E) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (models : ∀ v : HeightOneSpectrum (𝓞 K), LocalModel K E v)
    {X Y : Type*} (f : X → Y → E) (t : E) (k : Y → ℤ)
    (hlocal : ∀ v ∉ S, (models v).LocalReturns f t k)
    (σ : K.fixingSubgroup) :
    ∃ a : X, ∀ y : Y, σ.val (f a y) = f a y * (σ.val t / t) ^ k y := by
  obtain ⟨v, hv, hD⟩ :=
    CyclotomicPrimeDecomposition.exists_finite_place_uniform n E K σ S
  obtain ⟨a, ha⟩ := (models v).decomposition_returns f t k (hlocal v hv)
  let τ : FinitePlaceGalois.decompositionGroup K E (models v).place :=
    ⟨IntermediateField.fixingSubgroupEquiv K σ,
      hD (models v).place (models v).liesOver⟩
  exact ⟨a, fun y => ha τ y⟩

end Feit.CyclotomicLocalKummer
