import Feit.TrialitySixRowIsolationR32
import Feit.TrialityOriginalIsolatedR32
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Finite.Range

/-! The whole original isolated triality conclusion. The even case is already
the exact SixRow.no_nonidentity_isolated_of_even endpoint and needs no odd
Borel dictionary. Here the SAME canonical four-character family gives actual
cardinality and the genuine rational extension for every prescribed member.
No rational form, individual fixedness, or matched relation is an input. -/
noncomputable section
namespace Feit.TrialityIsolatedConclusionR32
open CyclicAutomorphismAmbient
open TrialityOriginalIsolatedR32
open G2OriginalScalarComplementR28 G2OriginalScalarMatchedPairR28
set_option Elab.async false

section Original
variable {S : Type} [Group S] [Fintype S] (phi : MulAut S)
  (p f : ℕ) (hp : p.Prime) (hf : 0 < f) (hodd : Odd (p ^ f))
  (A : G2OriginalIsolatedOddR29.FieldRecognition phi (3 * f))
  (D : BorelData phi p) (J : SeriesData D (p ^ f))
  (hS : BrauerRealisationInput S) (hA : BrauerRealisationInput (Ambient phi))
  (hH : BrauerRealisationInput (outer phi))

/-- Complexification of the already constructed literal rational projector range. -/
abbrev complexExtension (i : Fin 4) :=
  IntegralReduction.baseChange (O := ℚ) (k := ℂ) (G := Ambient phi)
    (M := OriginalRationalSpace phi p f hp hf hodd D J hS i)
    (originalRationalExtension phi p f hp hf hodd D J hS i)

/-- The existing full-stabilizer realization, at the same original index. -/
abbrev originalPair (i : Fin 4) :=
  original_realization phi p f hp hf hodd A D J hS hA hH i

theorem original_pair_coordinates (i : Fin 4) :
    (originalPair phi p f hp hf hodd A D J hS hA hH i).ambient = Ambient phi ∧
    (originalPair phi p f hp hf hodd A D J hS hA hH i).normal = normal phi ∧
    (originalPair phi p f hp hf hodd A D J hS hA hH i).lower = outer phi ∧
    normal phi ⊓ outer phi = ⊥ :=
  ⟨rfl, rfl, rfl, normal_inf_outer phi⟩

theorem original_pair_upper (i : Fin 4) (x : Ambient phi) :
    ((originalPair phi p f hp hf hodd A D J hS hA hH i).pair.upper.character x : ℂ) =
      (complexExtension phi p f hp hf hodd D J hS i).character x := by
  let U := upperCharacter phi p (p ^ f) D
    ((Nat.odd_pow_iff (Nat.ne_of_gt hf)).mp hodd) J
    (original_q_ge_three p f hp hf hodd) i
  change ((hA.realise U.realization).representation.character x : ℂ) = _
  have hu : ((hA.realise U.realization).representation.character x : ℂ) = U x :=
    ((hA.realise U.realization).affords x).trans (congrFun U.realization_character x)
  exact hu.trans (rationalExtension_character phi p (p ^ f) D
    ((Nat.odd_pow_iff (Nat.ne_of_gt hf)).mp hodd) J
    (original_q_ge_three p f hp hf hodd) hS i x).symm

theorem original_pair_lower (i : Fin 4) (x : outer phi) :
    ((originalPair phi p f hp hf hodd A D J hS hA hH i).pair.lower.character x : ℂ) = 1 := by
  let Y := Irr.ofOrdinary (trivialCharacter (G := outer phi))
  change ((hH.realise Y.realization).representation.character x : ℂ) = 1
  exact ((hH.realise Y.realization).affords x).trans
    ((congrFun Y.realization_character x).trans (trivialCharacter_value x))

theorem original_pair_alpha (i : Fin 4) :
    (originalPair phi p f hp hf hodd A D J hS hA hH i).pair.alpha =
      trivialCharacter (G := (normal phi ⊓ outer phi : Subgroup (Ambient phi))) := rfl

theorem literal_degrees :
    (J.character 0).degree = (p ^ f) ^ 8 + (p ^ f) ^ 4 + 1 ∧
    (J.character 1).degree = (p ^ f) ^ 3 * ((p ^ f) ^ 8 + (p ^ f) ^ 4 + 1) ∧
    (J.character 2).degree = (p ^ f) * ((p ^ f) ^ 8 + (p ^ f) ^ 4 + 1) ∧
    (J.character 3).degree = (p ^ f) ^ 4 * ((p ^ f) ^ 8 + (p ^ f) ^ 4 + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [TrialityFourConstituentsR32.degree, TrialityFourConstituentsR32.exponent]
      using J.degree (0 : Fin 4)
  · simpa [TrialityFourConstituentsR32.degree, TrialityFourConstituentsR32.exponent]
      using J.degree (1 : Fin 4)
  · simpa [TrialityFourConstituentsR32.degree, TrialityFourConstituentsR32.exponent]
      using J.degree (2 : Fin 4)
  · simpa [TrialityFourConstituentsR32.degree, TrialityFourConstituentsR32.exponent]
      using J.degree (3 : Fin 4)

/-- A conclusion about the concrete rational range and its same original pair.
This is an output predicate, never an independent source premise. -/
def CharacterConclusion (psi : Irr S) : Prop :=
  ∃ i : Fin 4, J.character i = psi ∧
    (∀ j, J.character j = psi → j = i) ∧
    (∀ g : S, (complexExtension phi p f hp hf hodd D J hS i).character
      (SemidirectProduct.inl g) = psi g) ∧
    Representation.IsIrreducible (complexExtension phi p f hp hf hodd D J hS i) ∧
    (∀ x : Ambient phi,
      ((originalPair phi p f hp hf hodd A D J hS hA hH i).pair.upper.character x : ℂ) =
        (complexExtension phi p f hp hf hodd D J hS i).character x) ∧
    (∀ x : outer phi,
      ((originalPair phi p f hp hf hodd A D J hS hA hH i).pair.lower.character x : ℂ) = 1) ∧
    (originalPair phi p f hp hf hodd A D J hS hA hH i).pair.alpha =
      trivialCharacter (G := (normal phi ⊓ outer phi : Subgroup (Ambient phi))) ∧
    Nonempty (CyclotomicMatchedPairRealization S psi.realization (characterStabilizer psi))

variable {C G K : Type*} [Group G] [Field K] [CharP K p]
  (T : TrialitySixRowIsolationR32.Geometry C G)
  (P : TrialitySixRowIsolationR32.Parameters T K)
  (Series : C → Set (Irr S))
  (hseries : Series (TrialitySixRowIsolationR32.s2 T P
    (TrialitySixRowIsolationR32.char_ne_two_of_odd p f hf hodd)) = Set.range J.character)

include hp hf hodd P hseries in
theorem series_finite_card (c : C) (hc : c ≠ T.identityClass)
    (hi : TrialitySixRowIsolationR32.Isolated T c) :
    (Series c).Finite ∧ Nat.card (Series c) = 4 := by
  have he := TrialitySixRowIsolationR32.isolated_class_eq_s2 T P
    (TrialitySixRowIsolationR32.char_ne_two_of_odd p f hf hodd) c hc hi
  rw [he, hseries]
  refine ⟨Set.finite_range J.character, ?_⟩
  simpa only [Nat.card_fin] using Nat.card_range_of_injective
    (TrialityFourConstituentsR32.character_injective (p ^ f)
      (original_q_ge_three p f hp hf hodd) J.character J.degree)

include P hseries in
theorem prescribed_character_conclusion (c : C) (hc : c ≠ T.identityClass)
    (hi : TrialitySixRowIsolationR32.Isolated T c) (psi : Irr S) (hpsi : psi ∈ Series c) :
    CharacterConclusion phi p f hp hf hodd A D J hS hA hH psi := by
  obtain ⟨i, he, hu⟩ := TrialitySixRowIsolationR32.unique_character_index_of_odd
    T P p f hp hf hodd Series J.character J.degree hseries c hc hi psi hpsi
  subst psi
  refine ⟨i, rfl, hu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact original_rational_extension_extends phi p f hp hf hodd D J hS i
  · exact original_rational_extension_irreducible phi p f hp hf hodd D J hS i
  · exact original_pair_upper phi p f hp hf hodd A D J hS hA hH i
  · exact original_pair_lower phi p f hp hf hodd A D J hS hA hH i
  · exact original_pair_alpha phi p f hp hf hodd A D J hS hA hH i
  · exact ⟨originalPair phi p f hp hf hodd A D J hS hA hH i⟩

include P hseries in
/-- Every member of the unique original odd isolated series, with finite
cardinality four, the literal degrees, and the genuine rational extension. -/
theorem odd_isolated_conclusion :
    (∃! c, c ≠ T.identityClass ∧ TrialitySixRowIsolationR32.Isolated T c) ∧
    ((J.character 0).degree = (p ^ f) ^ 8 + (p ^ f) ^ 4 + 1 ∧
      (J.character 1).degree = (p ^ f) ^ 3 * ((p ^ f) ^ 8 + (p ^ f) ^ 4 + 1) ∧
      (J.character 2).degree = (p ^ f) * ((p ^ f) ^ 8 + (p ^ f) ^ 4 + 1) ∧
      (J.character 3).degree = (p ^ f) ^ 4 * ((p ^ f) ^ 8 + (p ^ f) ^ 4 + 1)) ∧
    ∀ c, c ≠ T.identityClass → TrialitySixRowIsolationR32.Isolated T c →
      (Series c).Finite ∧ Nat.card (Series c) = 4 ∧
      ∀ psi ∈ Series c, CharacterConclusion phi p f hp hf hodd A D J hS hA hH psi := by
  refine ⟨TrialitySixRowIsolationR32.unique_nonidentity_isolated_of_odd T P p f hf hodd,
    literal_degrees phi p f D J, ?_⟩
  intro c hc hi
  obtain ⟨hfinite, hcard⟩ := series_finite_card phi p f hp hf hodd D J T P Series hseries c hc hi
  refine ⟨hfinite, hcard, ?_⟩
  exact prescribed_character_conclusion phi p f hp hf hodd A D J hS hA hH
    T P Series hseries c hc hi

end Original
end Feit.TrialityIsolatedConclusionR32
