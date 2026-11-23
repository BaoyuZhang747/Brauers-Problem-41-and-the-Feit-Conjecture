import Feit.F4IsolatedJordanAdapterR34
import Feit.F4IsolatedFactorDegreesR34
import Feit.F4IsolatedNonsplitFieldR34
import Feit.G2NonsplitOriginalSeriesBindingR43

/-! Original nonsplit isolated F4 source attachment for orders three and four.
The original character belongs to the actual rational series at t. Geometric
conjugacy to a standard representative s is descended by centralizer Lang,
and the same canonical Jordan bijection transports that character to s.
The pinned split torus gives both the inverter and field-parameter transport.
Rationality, field invariance, the rational extension and the matched relation
are then deductions, not source fields. The conclusion is for the ordinary
field-action image; it does not enlarge that image in characteristic two. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4NonsplitOriginalSourceBindingR44
open LangFixedTransporterR3 G2IsolatedRationalInversionR30
open G2IsolatedFieldParameterR30 CyclicAutomorphismAmbient
open G2OriginalScalarComplementR28

inductive Kind where
  | a2a2
  | a3a1

def parameterOrder : Kind → ℕ
  | .a2a2 => 3
  | .a3a1 => 4

def Labels : Kind → Type
  | .a2a2 => Fin 3 × Fin 3
  | .a3a1 => Fin 5 × Fin 2

def factorDegrees (c : Kind) (q : ℕ) : Labels c → ℕ × ℕ :=
  match c with
  | .a2a2 => F4IsolatedFactorDegreesR34.orderThreeDegrees q
  | .a3a1 => F4IsolatedFactorDegreesR34.orderFourDegrees q

theorem factorDegrees_injective (c : Kind) (q : ℕ) (hq : 2 ≤ q) :
    Function.Injective (factorDegrees c q) := by
  cases c
  · exact F4IsolatedFactorDegreesR34.orderThreeDegrees_injective q hq
  · exact F4IsolatedFactorDegreesR34.orderFourDegrees_injective q hq

theorem parameterOrder_cases (c : Kind) : parameterOrder c = 3 ∨ parameterOrder c = 4 := by
  cases c <;> simp [parameterOrder]

/-- The full canonical Jordan bijection counts the original series, with no
finite-rational-point direct-product assertion. -/
theorem original_series_card {S : Type} [Group S] (c : Kind)
    (series : Set (Irr S)) (jordan : Labels c ≃ series) :
    Nat.card series = match c with | .a2a2 => 9 | .a3a1 => 10 := by
  rw [← Nat.card_congr jordan]
  cases c <;> simp [Labels, Nat.card_prod]

/-- Both original nonsplit branches from precise canonical Jordan and torus
sources, before selecting a Jordan label or assuming a character property. -/
theorem original_relation_from_series
    {S D : Type} [Group S] [Fintype S] [Nontrivial S] [Group D]
    (c : Kind) (p f : ℕ) (hq : 2 ≤ p ^ f)
    (hqmod : p ^ f % parameterOrder c = parameterOrder c - 1)
    (phi : MulAut S) (horder : orderOf phi = f)
    (hfaithful : Function.Injective (CyclicLiftSourceTransportR14.action phi))
    (psi : MulAut D) (s t : fixedSubgroup (psi ^ f))
    (hs : orderOf s = parameterOrder c)
    (J : F4IsolatedJordanAdapterR34.JordanSource s phi (parameterOrder c)
      (factorDegrees c (p ^ f)))
    (hJpower : J.fieldPower = p)
    (hJparameter : J.fieldParameter = fieldParameter
      (psi ^ f) psi (power_commutes psi f) s)
    (T0 : Subgroup D)
    (hT0 : ∀ z : T0, psi (z : D) = (z : D) ^ p)
    (n : D) (hn : ∀ z : T0, n * (z : D) * n⁻¹ = (z : D)⁻¹)
    (g : D) (hg : g * (s : D) * g⁻¹ ∈ T0)
    (hLang : Function.Surjective (lang (centralizerFrobenius (psi ^ f) s)))
    (hLangPower : Function.Surjective (lang (centralizerFrobenius (psi ^ f) (s ^ p))))
    (geometric : D) (hgeometric : geometric * (s : D) * geometric⁻¹ = (t : D))
    (series : Set (Irr S)) (jordan : Labels c ≃ series)
    (htrace : ∀ j x, (jordan j).val x = J.character t j x)
    (chi : Irr S) (hchi : chi ∈ series)
    (hBA : BrauerRealisationInput (Ambient phi))
    (hBH : BrauerRealisationInput (outer phi)) :
    chi.field = ⊥ ∧
      ∃ U : Irr (Ambient phi),
        (∀ x : S, U (SemidirectProduct.inl x) = chi x) ∧ U.field = ⊥ ∧
        ∃ Q : CyclotomicMatchedPairRealization S chi.realization
            (CyclicLiftSourceTransportR14.action phi).range,
          Q.pair.alpha.field = ⊥ := by
  obtain ⟨v, hv⟩ := G2NonsplitOriginalSeriesBindingR43.rational_representative
    (psi ^ f) s t geometric hgeometric hLang
  let j := jordan.symm ⟨chi, hchi⟩
  have ht : J.character t j = chi := by
    have he := congrArg Subtype.val (jordan.apply_symm_apply ⟨chi, hchi⟩)
    apply Irr.ext
    intro x
    exact (htrace j x).symm.trans (congrArg (fun z : Irr S => z x) he)
  let i := (J.conjugationLabel t v).symm j
  have hi : J.character s i = chi := by
    have he := J.conjugation_character t v hv i
    rw [show J.conjugationLabel t v i = j from
      (J.conjugationLabel t v).apply_symm_apply j] at he
    exact he.symm.trans ht
  have hw : (g⁻¹ * n * g) * (s : D) * (g⁻¹ * n * g)⁻¹ = (s : D)⁻¹ :=
    geometric_inverter T0 n hn (s : D) g hg
  have hparameter : ∃ u : fixedSubgroup (psi ^ f),
      u * s ^ J.fieldPower * u⁻¹ = J.fieldParameter := by
    rw [hJpower, hJparameter]
    exact exists_rational_transporter (psi ^ f) psi (power_commutes psi f)
      p T0 hT0 s g hg hLangPower
  have hsource := F4IsolatedJordanAdapterR34.rational_and_invariant
    (psi ^ f) s (parameterOrder c) (parameterOrder_cases c) hs phi
    (factorDegrees c (p ^ f)) (factorDegrees_injective c (p ^ f) hq)
    J (g⁻¹ * n * g) hw hLang hparameter
  have hRat : ∀ x : S, ∃ r : ℚ, chi x = (r : ℂ) := by
    rw [← hi]
    exact hsource.1 i
  have hinv : ∀ x : S, chi (phi x) = chi x := by
    rw [← hi]
    exact hsource.2 i
  have hfield : chi.field = ⊥ := by
    apply le_antisymm ?_ bot_le
    apply characterField_le_iff.mpr
    intro x
    obtain ⟨r, hr⟩ := hRat x
    rw [hr]
    exact (⊥ : IntermediateField ℚ ℂ).algebraMap_mem r
  exact ⟨hfield, F4IsolatedNonsplitFieldR34.exists_original_nonsplit_field
    phi p f (parameterOrder c) horder hfaithful chi hRat hinv hBA hBH
    (parameterOrder_cases c) hqmod⟩

end Feit.F4NonsplitOriginalSourceBindingR44
