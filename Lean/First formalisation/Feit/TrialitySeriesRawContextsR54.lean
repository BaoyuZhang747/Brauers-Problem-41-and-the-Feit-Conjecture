import Feit.TrialityIsolatedOriginalSeriesBindingR44
import Feit.TrialityA2OriginalOddSeriesMatchedR49

/-! Two raw cases for the original triality dispatcher. Each field is an
antecedent of a retained original-series constructor. The original chi is
an external index, so series occurrence cannot select a replacement character.
These are internal application data, not a published whole-family premise.
Their inhabitants and the remaining cases are separate obligations. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.TrialitySeriesRawContextsR54
open CyclicAutomorphismAmbient LangFixedTransporterR3
open TrialityOriginalIsolatedR32 G2IsolatedRationalInversionR30
open TrialityIsolatedOriginalSeriesBindingR44

variable {S : Type} [Group S] [Fintype S]

/-- Raw four-label series, its geometric representative and original chi. -/
structure Isolated (Ddual : Type) [Group Ddual] (chi : Irr S) where
  phi : MulAut S
  p : ℕ
  f : ℕ
  prime : Nat.Prime p
  positive : 0 < f
  odd : Odd (p ^ f)
  recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3 * f)
  borel : BorelData phi p
  Fdual : MulAut Ddual
  s : fixedSubgroup Fdual
  t : fixedSubgroup Fdual
  series : fixedSubgroup Fdual → Set (Irr S)
  conjugacy : ∀ v x, series (v * x * v⁻¹) = series x
  source : SeriesSource phi p (p ^ f) borel Fdual s series
  g : Ddual
  geometric : g * (s : Ddual) * g⁻¹ = (t : Ddual)
  lang : Function.Surjective (LangFixedTransporterR3.lang
    (centralizerFrobenius Fdual s))
  brauer : BrauerRealisationInput S
  ambientBrauer : BrauerRealisationInput (Ambient phi)
  lowerBrauer : BrauerRealisationInput (G2OriginalScalarComplementR28.outer phi)
  occurrence : chi ∈ series t

/-- The retained rational extension gives the same original full stabilizer. -/
theorem Isolated.matched {Ddual : Type} [Group Ddual] {chi : Irr S}
    (D : Isolated Ddual chi) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
      Q.pair.alpha.field = ⊥ := by
  obtain ⟨i, hi, hdegree, htrace, hirr, Q, hQ⟩ :=
    original_isolated_rational_extension_and_relation
      D.phi D.p D.f D.prime D.positive D.odd D.recognition D.borel
      D.Fdual D.s D.t D.series D.conjugacy D.source D.g D.geometric D.lang
      D.brauer D.ambientBrauer D.lowerBrauer chi D.occurrence
  exact ⟨Q, hQ⟩

open EvenDTrialityA2InvarianceR44 TrialityOriginalFullRealizationR48
open TrialityA2OriginalSeriesR49

/-- Raw odd-f A2 parameter series with an exact original-label attachment. -/
structure A2Odd (T : Type) [Group T] (chi : Irr S) where
  phi : MulAut S
  f : ℕ
  recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3 * f)
  labels : Label → Irr S
  selected : Label
  original : labels selected = chi
  odd : Odd f
  q : ℤ
  delta : ℤ
  q_lower : 2 ≤ q
  sign : delta = 1 ∨ delta = -1
  t : T
  nontrivial : t ≠ 1
  period : t ^ (q ^ 2 + delta * q + 1) = 1
  parameterClass : t ^ q = t ∨ t ^ q = t⁻¹
  source : SeriesInput (conjugationAction (normal phi))
    (fun l => originalCharacter phi (labels l)) t
  scale : ℚ
  scale_nonzero : scale ≠ 0
  degree_formula : ∀ l, ((originalCharacter phi (labels l)).degree : ℚ) =
    scale * (degree q delta l : ℚ)
  ambientBrauer : BrauerRealisationInput (Ambient phi)
  lowerBrauer : BrauerRealisationInput (G2OriginalScalarComplementR28.outer phi)

/-- Parameter order and series stability are derived inside the retained
constructor, before transporting its exact selected label to the original chi. -/
theorem A2Odd.matched [Nontrivial S] {T : Type} [Group T] {chi : Irr S}
    (D : A2Odd T chi) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
      Q.normal ⊓ Q.lower = ⊥ ∧
      (∀ n : (Q.normal ⊓ Q.lower : Subgroup Q.ambient), Q.pair.alpha.character n = 1) ∧
      Q.pair.alpha.field = ⊥ := by
  have h := TrialityA2OriginalOddSeriesMatchedR49.original_odd_from_parameter_series
    D.phi D.f D.recognition D.labels D.odd D.q D.delta D.q_lower D.sign
    D.t D.nontrivial D.period D.parameterClass D.source D.scale D.scale_nonzero
    D.degree_formula D.ambientBrauer D.lowerBrauer D.selected
  rw [D.original] at h
  exact h

end Feit.TrialitySeriesRawContextsR54
