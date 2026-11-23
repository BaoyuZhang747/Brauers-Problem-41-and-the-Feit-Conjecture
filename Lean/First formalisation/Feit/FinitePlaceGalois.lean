import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Ideal.Pointwise
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
The exact completion/decomposition background used for the local-global step.
`CompletionData` retains the actual adic completions, their continuous base
embedding, and the decomposition-group isomorphism commuting on the number
field. Its existence is the classical completion theorem (Milne, Algebraic
Number Theory, v3.08, Proposition 8.10, printed p.139). No character, cocycle,
fixedness, or return conclusion occurs in this background interface.

Extensions from the finite completion to its algebraic closure are constructed
below using Mathlib's normal-extension theorem, rather than assumed.
-/

noncomputable section
namespace Feit.FinitePlaceGalois

open NumberField IsDedekindDomain
open scoped Pointwise

variable (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 E))

abbrev decompositionGroup := MulAction.stabilizer (E ≃ₐ[K] E) w.asIdeal

/-- Published completion background, expressed with the actual prime
stabilizer and actual adic completions. The lies-over hypothesis belongs to
the existence assertion, not to a supplied character-theoretic conclusion. -/
structure CompletionData where
  completionMap : v.adicCompletion K →+* w.adicCompletion E
  continuous_completionMap : Continuous completionMap
  completionMap_commutes : ∀ x : K,
    completionMap (algebraMap K (v.adicCompletion K) x) =
      algebraMap E (w.adicCompletion E) (algebraMap K E x)
  equiv : letI : Algebra (v.adicCompletion K) (w.adicCompletion E) :=
      completionMap.toAlgebra
    decompositionGroup K E w ≃*
      (w.adicCompletion E ≃ₐ[v.adicCompletion K] w.adicCompletion E)
  commutes : ∀ (σ : decompositionGroup K E w) (x : E),
    equiv σ (algebraMap E (w.adicCompletion E) x) =
      algebraMap E (w.adicCompletion E) (σ.val x)

/-- Proposition 8.10 of the cited source, together with the canonical
completion embedding preceding it. This is explicit published background. -/
def CompletionInput : Prop :=
  IsGalois K E → ∀ (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 E)),
    w.asIdeal.LiesOver v.asIdeal → Nonempty (CompletionData K E v w)

namespace CompletionData

variable {K E v w} (D : CompletionData K E v w)

theorem completionTower :
    letI : Algebra (v.adicCompletion K) (w.adicCompletion E) :=
      D.completionMap.toAlgebra
    IsScalarTower K (v.adicCompletion K) (w.adicCompletion E) := by
  let : Algebra (v.adicCompletion K) (w.adicCompletion E) := D.completionMap.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  apply RingHom.ext
  intro x
  exact (D.completionMap_commutes x).symm

theorem completionContinuousSMul :
    letI : Algebra (v.adicCompletion K) (w.adicCompletion E) :=
      D.completionMap.toAlgebra
    ContinuousSMul (v.adicCompletion K) (w.adicCompletion E) := by
  let : Algebra (v.adicCompletion K) (w.adicCompletion E) := D.completionMap.toAlgebra
  constructor
  change Continuous (fun p : v.adicCompletion K × w.adicCompletion E =>
    D.completionMap p.1 * p.2)
  exact (D.continuous_completionMap.comp continuous_fst).mul continuous_snd

/-- An algebraic closure of the finite local extension, also algebraic over
the base completion. -/
abbrev LocalClosure := AlgebraicClosure (w.adicCompletion E)

/-- A lift is chosen individually; no homomorphic section is asserted. -/
def absoluteLift (σ : decompositionGroup K E w) :
    letI : Algebra (v.adicCompletion K) (w.adicCompletion E) :=
      D.completionMap.toAlgebra
    LocalClosure (w := w) ≃ₐ[v.adicCompletion K] LocalClosure (w := w) := by
  let : Algebra (v.adicCompletion K) (w.adicCompletion E) := D.completionMap.toAlgebra
  let := D.completionTower
  let := D.completionContinuousSMul
  exact (D.equiv σ).liftNormal (LocalClosure (w := w))

def coefficientEmbedding : E →+* LocalClosure (w := w) :=
  (algebraMap (w.adicCompletion E) (LocalClosure (w := w))).comp
    (algebraMap E (w.adicCompletion E))

theorem absoluteLift_commutes (σ : decompositionGroup K E w) (x : E) :
    D.absoluteLift σ (coefficientEmbedding (w := w) x) =
      coefficientEmbedding (w := w) (σ.val x) := by
  letI : Algebra (v.adicCompletion K) (w.adicCompletion E) := D.completionMap.toAlgebra
  letI := D.completionTower
  letI := D.completionContinuousSMul
  change (D.equiv σ).liftNormal _
      (algebraMap (w.adicCompletion E) _ (algebraMap E _ x)) = _
  rw [AlgEquiv.liftNormal_commutes, D.commutes]
  rfl

theorem absoluteLift_eq_iff (σ : decompositionGroup K E w) (x y : E) :
    D.absoluteLift σ (coefficientEmbedding (w := w) x) =
      coefficientEmbedding (w := w) y ↔ σ.val x = y := by
  rw [D.absoluteLift_commutes]
  exact (coefficientEmbedding (w := w)).injective.eq_iff

end CompletionData
end Feit.FinitePlaceGalois
