import Feit.EvenDTrialityA2InvarianceR44
import Feit.UniqueSelectedIrrR2
import Feit.LinearCharacterFifthFieldR21
import Feit.ExtensionReturnFieldDegree
import Mathlib.FieldTheory.Galois.Infinite

/-! The actual A2 triality field deductions, for both parities. Distinct
degrees force the same upper character to be fixed when its original series
is Galois stable. For the lower group, the central series are indexed by the
actual linear characters. Their disjointness and coefficient covariance,
together with the exact three-label series, prove equality of each lower
character field with the original order-three line field.

The original three-label degree/source and series covariance/disjointness
bindings are explicit published-input applications. Rationality, third cyclotomic field
equality and individual coefficient fixedness are not premises. This does
not instantiate the original D4 or cohomological geometry. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDTrialityA2FieldsR44
open EvenDTrialityA2InvarianceR44 ExtensionReturnFieldDegree

variable {G : Type} [Group G] [Finite G]
  (q delta : ℤ) (hq : 2 ≤ q) (hdelta : delta = 1 ∨ delta = -1)
  (chi : Label → Irr G) (c : ℚ) (hc : c ≠ 0)
  (hdegree : ∀ l, ((chi l).degree : ℚ) = c * (degree q delta l : ℚ))
  (hG : BrauerRealisationInput G)

include hq hdelta hc hdegree in
/-- The degree argument acts on actual coefficient-conjugate characters. -/
theorem coefficient_fixed
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hseries : ∀ l, Irr.galoisConjugate hG sigma (chi l) ∈ Set.range chi)
    (l : Label) : Irr.galoisConjugate hG sigma (chi l) = chi l := by
  obtain ⟨m, hm⟩ := hseries l
  have hd := congrArg (fun rho : Irr G => rho.degree) hm
  rw [Irr.degree_galoisConjugate_r2] at hd
  have hml := character_degree_injective q delta hq hdelta chi c hc hdegree hd
  simpa only [hml] using hm.symm

include hq hdelta hc hdegree in
/-- All three original upper characters are rational, once the published
power-conjugacy application places each conjugate in the same series. -/
theorem upper_field_eq_bot
    (hseries : ∀ sigma l, Irr.galoisConjugate hG sigma (chi l) ∈ Set.range chi)
    (l : Label) : (chi l).field = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply (Irr.field_le_iff_galois_fixed_numberField_r2 hG (chi l) ⊥ bot_le).mpr
  intro sigma
  exact coefficient_fixed q delta hq hdelta chi c hc hdegree hG sigma.val
    (hseries sigma.val) l

def line (eta : G →* ℂˣ) : Irr G :=
  Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter eta)

@[simp] theorem line_apply (eta : G →* ℂˣ) (g : G) : line eta g = (eta g : ℂ) :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter_character eta g

theorem line_galois (eta : G →* ℂˣ)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    Irr.galoisConjugate hG sigma (line eta) =
      line (LinearCharacterGalois.coefficient sigma eta) := by
  have hv (g : G) : (line eta).closureValue g =
      (LinearCharacterGalois.closure eta g : cyclotomicClosure) := by
    apply Subtype.ext
    simp only [Irr.closureValue_coe, line_apply, LinearCharacterGalois.closure_coe]
  ext g
  simp only [Irr.galoisConjugate_apply, hv, line_apply,
    LinearCharacterGalois.coefficient_coe]

theorem line_injective : Function.Injective (line (G := G)) := by
  intro eta theta h
  ext g
  simpa only [line_apply] using congrArg (fun rho : Irr G => rho g) h

variable (eta : G →* ℂˣ)
  (series : (G →* ℂˣ) → Set (Irr G))
  (hlabels : series eta = Set.range chi)
  (hdisjoint : ∀ eta theta rho, rho ∈ series eta → rho ∈ series theta → eta = theta)
  (hcovariance : ∀ sigma l, Irr.galoisConjugate hG sigma (chi l) ∈
    series (LinearCharacterGalois.coefficient sigma eta))

include hq hdelta hc hdegree hlabels hdisjoint hcovariance in
/-- Disjoint central series give the reverse implication; exact degrees
give the forward series-to-character implication. The same eta is retained. -/
theorem lower_fixed_iff_line
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (l : Label) :
    Irr.galoisConjugate hG sigma (chi l) = chi l ↔
      Irr.galoisConjugate hG sigma (line eta) = line eta := by
  rw [line_galois hG eta sigma]
  constructor
  · intro hfix
    have hm : chi l ∈ series eta := by rw [hlabels]; exact ⟨l, rfl⟩
    have ht := hcovariance sigma l
    rw [hfix] at ht
    have he := hdisjoint _ _ (chi l) ht hm
    exact congrArg line he
  · intro hfix
    have he := line_injective hfix
    apply coefficient_fixed q delta hq hdelta chi c hc hdegree hG sigma
    intro m
    have hm := hcovariance sigma m
    rwa [he, hlabels] at hm

include hq hdelta hc hdegree hlabels hdisjoint hcovariance in
/-- The exact lower field is obtained from its proved Galois stabilizer,
not assumed as a character-field input. -/
theorem lower_field_eq_line (l : Label) : (chi l).field = (line eta).field := by
  have hs : (characterFieldInClosure (chi l)).fixingSubgroup =
      (characterFieldInClosure (line eta)).fixingSubgroup := by
    ext sigma
    rw [mem_characterFieldInClosure_fixing, mem_characterFieldInClosure_fixing,
      ← Irr.galoisConjugate_eq_self_iff hG, ← Irr.galoisConjugate_eq_self_iff hG]
    exact lower_fixed_iff_line q delta hq hdelta chi c hc hdegree hG
      eta series hlabels hdisjoint hcovariance sigma l
  have hf := congrArg (IntermediateField.fixedField (F := ℚ) (E := cyclotomicClosure)) hs
  simp only [InfiniteGalois.fixedField_fixingSubgroup] at hf
  have he := congrArg IntermediateField.lift hf
  simpa only [characterFieldInClosure_lift] using he

include hq hdelta hc hdegree hlabels hdisjoint hcovariance in
/-- The manuscript's K = Q(zeta_3) for all three original lower labels. -/
theorem lower_field_eq_third_cyclotomic (horder : orderOf eta = 3) (l : Label) :
    (chi l).field = cyclotomicField 3 := by
  rw [lower_field_eq_line q delta hq hdelta chi c hc hdegree hG
    eta series hlabels hdisjoint hcovariance l]
  have hv : (line eta : G → ℂ) = fun g => (eta g : ℂ) := funext (line_apply eta)
  rw [Irr.field, hv, linearCharacter_field_eq_cyclotomic,
    LinearCharacterFifthFieldR21.image_card_eq_orderOf, horder]

end Feit.EvenDTrialityA2FieldsR44
