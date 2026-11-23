import Feit.TrialityOriginalIsolatedR32
import Feit.G2NonsplitOriginalSeriesBindingR43

/-! Original isolated odd 3D4 rational-series attachment.
DM1987 Theorem4.3(a)/Table4.4 supplies the actual four-label series,
its degrees and multiplicity-free Borel induction. Rational conjugacy of
series and the connected-centralizer Lang input move the ORIGINAL t to the
standard involution s. The unchanged chi then receives the retained R32
rational representation, full-inertia pair and literal trivial lower field.
No individual rationality, fixedness, occurrence at s, or extension is input. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.TrialityIsolatedOriginalSeriesBindingR44
open TrialityOriginalIsolatedR32 CyclicAutomorphismAmbient
open LangFixedTransporterR3 G2IsolatedRationalInversionR30
open scoped BigOperators

/-- Raw published four-label data, tied to the actual rational series. -/
structure SeriesSource {S Ddual : Type} [Group S] [Group Ddual] [Finite S]
    (phi : MulAut S) (p q : ℕ) (B : BorelData phi p)
    (Fdual : MulAut Ddual) (s : fixedSubgroup Fdual)
    (series : fixedSubgroup Fdual → Set (Irr S)) where
  labels : Fin 4 ≃ series s
  degree : ∀ i, (labels i).val.degree = TrialityFourConstituentsR32.degree q i
  induced_sum : ∀ g,
    inducedCharacterFunction B.B (fun b => (theta B b : ℂ)) g =
      ∑ i, (labels i).val g

/-- The old native engine consumes the SAME four characters and induced trace. -/
def seriesData {S Ddual : Type} [Group S] [Group Ddual] [Finite S]
    {phi : MulAut S} {p q : ℕ} {B : BorelData phi p}
    {Fdual : MulAut Ddual} {s : fixedSubgroup Fdual}
    {series : fixedSubgroup Fdual → Set (Irr S)}
    (source : SeriesSource phi p q B Fdual s series) : SeriesData B q where
  character i := (source.labels i).val
  degree := source.degree
  induced_sum := source.induced_sum

/-- Geometric representative transport and the actual label bijection derive
membership at s without choosing a replacement for the original chi. -/
theorem original_occurrence {S Ddual : Type} [Group S] [Group Ddual] [Finite S]
    {phi : MulAut S} {p q : ℕ} {B : BorelData phi p}
    (Fdual : MulAut Ddual) (s t : fixedSubgroup Fdual)
    (series : fixedSubgroup Fdual → Set (Irr S))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (source : SeriesSource phi p q B Fdual s series)
    (g : Ddual) (hg : g * (s : Ddual) * g⁻¹ = (t : Ddual))
    (hLang : Function.Surjective (lang (centralizerFrobenius Fdual s)))
    (chi : Irr S) (hchi : chi ∈ series t) :
    ∃ i : Fin 4, (seriesData source).character i = chi := by
  obtain ⟨v,hv⟩ := G2NonsplitOriginalSeriesBindingR43.rational_representative
    Fdual s t g hg hLang
  have he : series t = series s := by rw [← hv,hseries]
  have hc : chi ∈ series s := he ▸ hchi
  let i := source.labels.symm ⟨chi,hc⟩
  exact ⟨i,congrArg Subtype.val (source.labels.apply_symm_apply ⟨chi,hc⟩)⟩

/-- Actual rational space/representation and the full-stabilizer relation for
an arbitrary original member of the isolated series; all R32 proofs reused. -/
theorem original_isolated_rational_extension_and_relation
    {S Ddual : Type} [Group S] [Fintype S] [Group Ddual]
    (phi : MulAut S) (p f : ℕ) (hprime : Nat.Prime p) (hf : 0 < f)
    (hodd : Odd (p ^ f))
    (A : G2OriginalIsolatedOddR29.FieldRecognition phi (3 * f))
    (B : BorelData phi p)
    (Fdual : MulAut Ddual) (s t : fixedSubgroup Fdual)
    (series : fixedSubgroup Fdual → Set (Irr S))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (source : SeriesSource phi p (p ^ f) B Fdual s series)
    (g : Ddual) (hg : g * (s : Ddual) * g⁻¹ = (t : Ddual))
    (hLang : Function.Surjective (lang (centralizerFrobenius Fdual s)))
    (hS : BrauerRealisationInput S) (hA : BrauerRealisationInput (Ambient phi))
    (hH : BrauerRealisationInput (G2OriginalScalarComplementR28.outer phi))
    (chi : Irr S) (hchi : chi ∈ series t) :
    ∃ i : Fin 4, (seriesData source).character i = chi ∧
      chi.degree = TrialityFourConstituentsR32.degree (p ^ f) i ∧
      (∀ x : S,
        (IntegralReduction.baseChange (O := ℚ) (k := ℂ) (G := Ambient phi)
          (M := OriginalRationalSpace phi p f hprime hf hodd B (seriesData source) hS i)
          (originalRationalExtension phi p f hprime hf hodd B (seriesData source) hS i)).character
            (SemidirectProduct.inl x) = chi x) ∧
      Representation.IsIrreducible
        (IntegralReduction.baseChange (O := ℚ) (k := ℂ) (G := Ambient phi)
          (M := OriginalRationalSpace phi p f hprime hf hodd B (seriesData source) hS i)
          (originalRationalExtension phi p f hprime hf hodd B (seriesData source) hS i)) ∧
      ∃ Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
        Q.pair.alpha.field = ⊥ := by
  obtain ⟨i,hi⟩ := original_occurrence Fdual s t series hseries source g hg hLang chi hchi
  refine ⟨i,hi,?_,?_,?_,?_⟩
  · rw [← hi]
    exact source.degree i
  · intro x
    rw [← hi]
    exact original_rational_extension_extends phi p f hprime hf hodd B
      (seriesData source) hS i x
  · exact original_rational_extension_irreducible phi p f hprime hf hodd B
      (seriesData source) hS i
  · rw [← hi]
    exact ⟨original_realization phi p f hprime hf hodd A B (seriesData source) hS hA hH i,
      original_lower_field phi p f hprime hf hodd A B (seriesData source) hS hA hH i⟩

end Feit.TrialityIsolatedOriginalSeriesBindingR44
