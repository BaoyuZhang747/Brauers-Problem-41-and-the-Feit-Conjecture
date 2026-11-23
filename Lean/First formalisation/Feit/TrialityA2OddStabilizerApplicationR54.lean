import Feit.TrialityA2StabilizerIncidenceR54
import Feit.TrialityA2OriginalOddSeriesMatchedR49

/-! Original odd-f A2 endpoint with the parameter-class premise removed.
Divisibility concerns the prescribed original chi, before selecting the
normalizer orbit or deriving parameter order. The same label is returned.
Actual root/series/normalizer dictionary inhabitants remain internal.
-/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2OddStabilizerApplicationR54
open CyclicAutomorphismAmbient TrialityOriginalFullRealizationR48
open EvenDTrialityA2InvarianceR44 TrialityA2OriginalSeriesR49
open TrialityA2StabilizerIncidenceR54 CyclicCharacterStabilizerR12

theorem original_odd_from_stabilizer_incidence
    {S T Ddual Z N : Type} [Group S] [Fintype S] [Nontrivial S]
    [Group T] [Group Ddual] [Group Z] [Group N]
    (phi : MulAut S) (f : ℕ)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3 * f))
    (labels : Label → Irr S) (selected : Label) (chi : Irr S)
    (hsame : labels selected = chi) (hf : Odd f)
    (hthree : 3 ∣ Nat.card (stabilizer phi chi))
    (q : ℕ) (delta : ℤ) (hq : 2 ≤ q) (hdelta : delta = 1 ∨ delta = -1)
    (t : T) (hne : t ≠ 1) (hperiod : t ^ ((q : ℤ)^2 + delta * q + 1) = 1)
    (B : NormalizerData Ddual Z N) (j : T →* Z) (hj : Function.Injective j)
    (ht : j t ∈ B.regular) (htq : j (t ^ q) ∈ B.regular)
    (series : Ddual → Set (Irr S))
    (hcov : ∀ u : T, ∀ psi ∈ series (B.embedding (j u)),
      Irr.automorphism (phi ^ f) psi ∈ series (B.embedding (j (u ^ q))))
    (hdisjoint : ∀ u v : Ddual, ∀ psi : Irr S, psi ∈ series u → psi ∈ series v →
      ∃ g : Ddual, g * u * g⁻¹ = v)
    (hchi : chi ∈ series (B.embedding (j t)))
    (D : SeriesInput (conjugationAction (normal phi))
      (fun l => originalCharacter phi (labels l)) t)
    (scale : ℚ) (hscale : scale ≠ 0)
    (hdegree : ∀ l, ((originalCharacter phi (labels l)).degree : ℚ) =
      scale * (degree (q : ℤ) delta l : ℚ))
    (hBA : BrauerRealisationInput (Ambient phi))
    (hBH : BrauerRealisationInput (G2OriginalScalarComplementR28.outer phi)) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
      Q.normal ⊓ Q.lower = ⊥ ∧
      (∀ n : (Q.normal ⊓ Q.lower : Subgroup Q.ambient), Q.pair.alpha.character n = 1) ∧
      Q.pair.alpha.field = ⊥ := by
  have hc := parameter_class_from_actual_stabilizer phi chi f q recognition.order
    hthree B j hj t ht htq series hcov hdisjoint hchi
  have hcInt : t ^ (q : ℤ) = t ∨ t ^ (q : ℤ) = t⁻¹ := by
    simpa only [zpow_natCast] using hc
  have hqInt : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have h := TrialityA2OriginalOddSeriesMatchedR49.original_odd_from_parameter_series
    phi f recognition labels hf (q : ℤ) delta hqInt hdelta t hne hperiod hcInt
    D scale hscale hdegree hBA hBH selected
  rw [hsame] at h
  exact h

end Feit.TrialityA2OddStabilizerApplicationR54
