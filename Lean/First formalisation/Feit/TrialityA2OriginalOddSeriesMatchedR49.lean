import Feit.TrialityA2OriginalSeriesR49
import Feit.TrialityA2OddFullOriginalR48

/-! Same original T4 odd-f endpoint, with series stability now derived from
the actual torus period and prime-to-order power covariance. No rationality,
individual invariance or already-stable three-character series is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2OriginalOddSeriesMatchedR49
open CyclicAutomorphismAmbient TrialityOriginalFullRealizationR48
open EvenDTrialityA2InvarianceR44 TrialityA2OriginalParameterR49
open TrialityA2OriginalSeriesR49

theorem original_odd_from_parameter_series
    {S T : Type} [Group S] [Fintype S] [Nontrivial S] [Group T]
    (phi : MulAut S) (f : ℕ)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3*f))
    (chi : Label → Irr S) (hf : Odd f)
    (q delta : ℤ) (hq : 2≤q) (hdelta : delta=1 ∨ delta=-1)
    (t : T) (hne : t≠1) (hperiod : t^(q^2+delta*q+1)=1)
    (hclass : t^q=t ∨ t^q=t⁻¹)
    (D : SeriesInput (conjugationAction (normal phi))
      (fun l => originalCharacter phi (chi l)) t)
    (scale : ℚ) (hscale : scale≠0)
    (hdegree : ∀ l, ((originalCharacter phi (chi l)).degree : ℚ)=
      scale*(degree q delta l : ℚ))
    (hBA : BrauerRealisationInput (Ambient phi))
    (hBH : BrauerRealisationInput (G2OriginalScalarComplementR28.outer phi)) :
    ∀ l, ∃ Q : CyclotomicMatchedPairRealization S (chi l).realization (characterStabilizer (chi l)),
      Q.normal ⊓ Q.lower=⊥ ∧
      (∀ n : (Q.normal ⊓ Q.lower : Subgroup Q.ambient), Q.pair.alpha.character n=1) ∧
      Q.pair.alpha.field=⊥ := by
  have ho := (original_parameter_order_three q delta hdelta t hne hperiod hclass).1
  exact TrialityA2OddFullOriginalR48.original_odd_full_stabilizer phi f recognition chi
    hf q delta hq hdelta scale hscale hdegree D.brauer
    (SeriesInput.galois_series (conjugationAction (normal phi))
      (fun l => originalCharacter phi (chi l)) t D ho)
    (SeriesInput.actor_series (conjugationAction (normal phi))
      (fun l => originalCharacter phi (chi l)) t D ho) hBA hBH

#check original_odd_from_parameter_series
end Feit.TrialityA2OriginalOddSeriesMatchedR49
