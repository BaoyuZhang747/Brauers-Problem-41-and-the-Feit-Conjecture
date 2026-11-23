import Feit.F4IsolatedOriginalSourceBindingR44
import Feit.F4OriginalGammaSeriesBindingR44

/-! The six original unequal F4 labels in characteristic two, with the
matched relation transported from the same ordinary field-action image to
their literal full automorphism stabilizer. Original field order and
faithfulness follow from the retained exceptional-automorphism recognition.
The gamma swap, census and stabilizer are derived from the same canonical
Jordan source, never asserted as conclusions of a source field. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4UnequalOriginalConclusionR44
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient LangFixedTransporterR3
open G2IsolatedRationalInversionR30 G2IsolatedFieldParameterR30
open F4IsolatedOriginalSourceBindingR44

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))] [Nontrivial (fixed sigma (2 * f))]
local notation "S" => fixed sigma (2 * f)
local notation "gamma" => automorphism sigma (2 * f) hr

/-- Exact six-character census and original unequal-character conclusion.
The four class/residue source interpretations remain precisely stated. -/
theorem original_unequal_conclusion
    (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)
    {D : Type} [Group D] (psi delta : MulAut D)
    (hcomm : ∀ x, (psi ^ f) (delta x) = delta ((psi ^ f) x))
    (t : fixedSubgroup (psi ^ f)) (hq : 2 ≤ 2 ^ f) (degree : Fin 3 → ℕ)
    (hshape : degree = G2SplitJordanRationalityR31.splitDegree (2 ^ f) ∨
      degree = G2IsolatedJordanAdapterR30.unitaryDegree (2 ^ f))
    (J : F4IsolatedJordanAdapterR34.JordanSource t (gamma ^ 2) 3
      (fun j : Fin 3 × Fin 3 => (degree j.1,degree j.2)))
    (geometric : D) (hgeometric : geometric * (t : D) * geometric⁻¹ = delta (t : D))
    (hLang : Function.Surjective (lang (centralizerFrobenius (psi ^ f) t)))
    (gammaLabel : Equiv.Perm (Fin 3 × Fin 3))
    (hdegree : ∀ j, (degree (gammaLabel j).1,degree (gammaLabel j).2) =
      (degree j.2,degree j.1))
    (hcovariance : ∀ j x, J.character t j x =
      J.character (fieldParameter (psi ^ f) delta hcomm t) (gammaLabel j) ((gamma).symm x))
    (isolated : fixedSubgroup (psi ^ f) → Prop)
    (centralizerClass : fixedSubgroup (psi ^ f) → Option IsolatedClass)
    (series : fixedSubgroup (psi ^ f) → Set (Irr S))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (jordan : (Fin 3 × Fin 3) ≃ series t)
    (htrace : ∀ j x, (jordan j).val x = J.character t j x)
    (C : ParameterClassification 2 (fixedSubgroup (psi ^ f)) isolated centralizerClass)
    (B : OriginalSources (gamma ^ 2) 2 f psi isolated centralizerClass series)
    (ht : isolated t) (hne : t ≠ 1)
    (chi : Irr S) (hchi : chi ∈ series t)
    (hunequal : (jordan.symm ⟨chi,hchi⟩).1 ≠ (jordan.symm ⟨chi,hchi⟩).2)
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T) :
    Nat.card (Set.range (fun j : {z : Fin 3 × Fin 3 // z.1 ≠ z.2} =>
      (jordan j.val).val)) = 6 ∧
    characterStabilizer chi =
      (CyclicSquareAmbientR19.squareSubgroup gamma).map A.equivalence.toMonoidHom ∧
    Nonempty (CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi)) := by
  have horder : orderOf (gamma ^ 2) = f := by
    rw [orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0)
      (by rw [A.order]; exact dvd_mul_right 2 f), A.order]
    omega
  have hfaith : Function.Injective (CyclicLiftSourceTransportR14.action (gamma ^ 2)) := by
    rw [G2OriginalFieldAmbientR28.action_square sigma f hr,
      G2OriginalFaithfulAmbientR28.action_eq sigma f hr A]
    exact A.equivalence.injective.comp (CyclicSquareAmbientR19.inclusion_injective gamma)
  have hpair := original_isolated_field_relation (gamma ^ 2) 2 f psi hq horder hfaith
    isolated centralizerClass series hseries C B t ht hne chi hchi hBrauer
  have hstab := F4OriginalGammaSeriesBindingR44.original_unequal_stabilizer
    sigma f hr A (2 ^ f) hq (psi ^ f) delta hcomm t degree hshape J
    geometric hgeometric hLang gammaLabel hdegree hcovariance (series t) jordan
    htrace chi hchi hunequal
  have himage : (CyclicLiftSourceTransportR14.action (gamma ^ 2)).range =
      characterStabilizer chi := by
    have he := hstab.2
    rw [← MonoidHom.range_comp] at he
    exact he
  rw [himage] at hpair
  exact ⟨(F4OriginalGammaSeriesBindingR44.original_series_census (series t) jordan).2.1,
    hstab.1,hpair⟩

end Feit.F4UnequalOriginalConclusionR44
