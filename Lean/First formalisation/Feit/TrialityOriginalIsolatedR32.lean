import Feit.TrialityFourConstituentsR32
import Feit.RationalLineInductionR32
import Feit.RationalIsotypicDescentR32
import Feit.G2BorelOriginalInducedTraceR31
import Feit.G2OriginalIsolatedOddR29
import Feit.VirtualFiberProductTransport

/-! The actual odd isolated triality family. The published inducing character,
four-label sum and degrees feed the original full-outer Borel construction.
Individual fixedness, rationality and multiplicity are derived. The rational
projector range is an actual Q-form of the SAME selected extension. -/
noncomputable section
open scoped Classical BigOperators TensorProduct
namespace Feit.TrialityOriginalIsolatedR32
open CyclicAutomorphismAmbient G2QuadraticBorelInductionR31
open MultiplicityOneSelectionR6
set_option Elab.async false

/-- Actual standard torus, Borel and positive Frobenius; eta is dual to s2. -/
structure BorelData {S : Type} [Group S] (phi : MulAut S) (p : ℕ) where
  B : Subgroup S
  T : Subgroup S
  quotient : B →* T
  quotient_surjective : Function.Surjective quotient
  outerAction : Subgroup.zpowers phi →* MulAut B
  covariance : ∀ e b, (outerAction e b : S) = e.val (b : S)
  tau : MulAut T
  quotient_generator : ∀ b, quotient (outerAction (generatorAut phi) b) = tau (quotient b)
  frobenius : ∀ t, tau t = t ^ p
  eta : T →* ℂˣ
  nontrivial : eta ≠ 1
  quadratic : ∀ t, eta t ^ 2 = 1

def theta {S : Type} [Group S] {phi : MulAut S} {p : ℕ}
    (D : BorelData phi p) : D.B →* ℂˣ := D.eta.comp D.quotient

theorem theta_quadratic {S : Type} [Group S] {phi : MulAut S} {p : ℕ}
    (D : BorelData phi p) (b : D.B) : theta D b ^ 2 = 1 := D.quadratic _

theorem theta_fixed {S : Type} [Group S] {phi : MulAut S} {p : ℕ}
    (D : BorelData phi p) (hp : Odd p) (b : D.B) :
    theta D (D.outerAction (generatorAut phi) b) = theta D b := by
  change D.eta (D.quotient (D.outerAction (generatorAut phi) b)) = D.eta (D.quotient b)
  rw [D.quotient_generator]
  exact G2QuadraticTorusFixedCharacterR30.ordinary_fixed
    D.eta D.quadratic D.tau p hp D.frobenius _

/-- SAME canonical s2 family and Carter/DM induction formula, in degree order 0,3,1,4. -/
structure SeriesData {S : Type} [Group S] [Finite S] {phi : MulAut S} {p : ℕ}
    (D : BorelData phi p) (q : ℕ) where
  character : Fin 4 → Irr S
  degree : ∀ i, (character i).degree = TrialityFourConstituentsR32.degree q i
  induced_sum : ∀ g, inducedCharacterFunction D.B (fun b => (theta D b : ℂ)) g =
    ∑ i, character i g

section Construction
variable {S : Type} [Group S] [Fintype S] (phi : MulAut S) (p q : ℕ)
  (D : BorelData phi p) (hp : Odd p) (J : SeriesData D q) (hq : 3 ≤ q)

local instance ambientFintype : Fintype (Ambient phi) := Fintype.ofFinite _

abbrev ComplexSpace := Space phi D.B D.outerAction D.covariance (theta D) (theta_fixed D hp)

def ambientRepresentation : Representation ℂ (Ambient phi) (ComplexSpace phi p D hp) :=
  induced phi D.B D.outerAction D.covariance (theta D) (theta_fixed D hp)

theorem ambient_total (g : S) :
    (ambientRepresentation phi p D hp).character (SemidirectProduct.inl g) =
      ∑ i, J.character i g :=
  (G2BorelOriginalInducedTraceR31.original_character phi D.B D.outerAction
    D.covariance (theta D) (theta_fixed D hp) g).trans (J.induced_sum g)

theorem ambient_rational (a : Ambient phi) :
    ∃ c : ℚ, (ambientRepresentation phi p D hp).character a = (c : ℂ) :=
  induced_rational phi D.B D.outerAction D.covariance (theta D)
    (theta_fixed D hp) (theta_quadratic D) a

include hp in
theorem total_fixed (g : S) : (∑ i, J.character i (phi g)) = ∑ i, J.character i g := by
  rw [← ambient_total phi p q D hp J (phi g), ← ambient_total phi p q D hp J g]
  have he := congrArg Subtype.val (conjugation_generator phi g)
  change SemidirectProduct.inr (generatorAut phi) * SemidirectProduct.inl g *
    (SemidirectProduct.inr (generatorAut phi))⁻¹ = SemidirectProduct.inl (phi g) at he
  rw [← he]
  exact Representation.char_conj (ambientRepresentation phi p D hp) _ _

include hp hq in
theorem character_fixed (i : Fin 4) (g : S) : J.character i (phi g) = J.character i g :=
  TrialityFourConstituentsR32.constituent_domain_fixed q hq J.character J.degree phi
    (total_fixed phi p q D hp J) i g

include hp hq in
theorem character_field (hS : BrauerRealisationInput S) (i : Fin 4) :
    (J.character i).field = ⊥ := by
  apply TrialityFourConstituentsR32.constituent_field q hq J.character J.degree hS
  intro g
  rw [← ambient_total phi p q D hp J g]
  exact ambient_rational phi p D hp _

include hp hq in
theorem character_rational (hS : BrauerRealisationInput S) (i : Fin 4) (g : S) :
    ∃ c : ℚ, J.character i g = (c : ℂ) := by
  have hm := mem_characterField (J.character i : S → ℂ) g
  change J.character i g ∈ (J.character i).field at hm
  rw [character_field phi p q D hp J hq hS i] at hm
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
  exact ⟨c, by simpa using hc.symm⟩

include hp hq in
theorem normal_rational (hS : BrauerRealisationInput S) (i : Fin 4) (n : normal phi) :
    ∃ c : ℚ, normalCharacter phi (J.character i) n = (c : ℂ) := by
  simpa only [normalCharacter_apply] using
    character_rational phi p q D hp J hq hS i ((normalEquiv phi).symm n)

include hq in
theorem normal_multiplicity (i : Fin 4) :
    characterInnerProduct (normalCharacter phi (J.character i) : normal phi → ℂ)
      ((ambientRepresentation phi p D hp).character ∘ (normal phi).subtype) = 1 := by
  have h := VirtualFiberProduct.pairing_comp_equiv (normalEquiv phi)
    (normalCharacter phi (J.character i) : normal phi → ℂ)
    (fun n : normal phi => (ambientRepresentation phi p D hp).character (n : Ambient phi))
  have ht := TrialityFourConstituentsR32.constituent_multiplicity q hq J.character J.degree
    (fun g => (ambientRepresentation phi p D hp).character (SemidirectProduct.inl g))
    (ambient_total phi p q D hp J) i
  change characterInnerProduct (normalCharacter phi (J.character i) : normal phi → ℂ)
    (fun n : normal phi => (ambientRepresentation phi p D hp).character (n : Ambient phi)) = 1
  exact h.symm.trans (by
    simpa only [normalCharacter_apply, MulEquiv.symm_apply_apply, normalEquiv_val] using ht)

abbrev RationalAmbientSpace := RationalLineInductionR32.Space
  (inducingSubgroup phi D.B D.outerAction D.covariance)
  (rangeCharacter phi D.B D.outerAction D.covariance (theta D) (theta_fixed D hp))
  (rangeCharacter_rational phi D.B D.outerAction D.covariance (theta D)
    (theta_fixed D hp) (theta_quadratic D))

def rationalAmbient : Representation ℚ (Ambient phi) (RationalAmbientSpace phi p D hp) :=
  RationalLineInductionR32.rationalInduction _ _ _

def ambientComplexification : Representation.Equiv
    (IntegralReduction.baseChange (k := ℂ) (rationalAmbient phi p D hp))
    (ambientRepresentation phi p D hp) :=
  RationalLineInductionR32.complexificationEquiv _ _ _

variable (hS : BrauerRealisationInput S)

abbrev RationalSpace (i : Fin 4) := LinearMap.range
  (RationalIsotypicDescentR32.rationalOperator (normal phi) (normalCharacter phi (J.character i))
    (normal_rational phi p q D hp J hq hS i)
    (rationalAmbient phi p D hp))

def rationalExtension (i : Fin 4) : Representation ℚ (Ambient phi)
    (RationalSpace phi p q D hp J hq hS i) :=
  RationalIsotypicDescentR32.rationalRepresentation (normal phi)
    (normalCharacter phi (J.character i))
    (normal_rational phi p q D hp J hq hS i)
    (rationalAmbient phi p D hp) (ambientRepresentation phi p D hp)
    (ambientComplexification phi p D hp)
    (normalCharacter_invariant phi (J.character i) (character_fixed phi p q D hp J hq i))

def complexificationEquiv (i : Fin 4) : Representation.Equiv
    (IntegralReduction.baseChange (O := ℚ) (k := ℂ) (G := Ambient phi)
      (M := RationalSpace phi p q D hp J hq hS i)
      (rationalExtension phi p q D hp J hq hS i))
    (selectedRepresentation (normal phi) (normalCharacter phi (J.character i))
      (normalCharacter_invariant phi (J.character i) (character_fixed phi p q D hp J hq i))
      (ambientRepresentation phi p D hp)) :=
  RationalIsotypicDescentR32.complexificationEquiv _ _ _ _ _ _ _

theorem rationalExtension_extends (i : Fin 4) (g : S) :
    (IntegralReduction.baseChange (O := ℚ) (k := ℂ) (G := Ambient phi)
      (M := RationalSpace phi p q D hp J hq hS i)
      (rationalExtension phi p q D hp J hq hS i)).character (SemidirectProduct.inl g) =
      J.character i g := by
  rw [Representation.char_iso (k := ℂ) (G := Ambient phi)
    (V := ℂ ⊗[ℚ] RationalSpace phi p q D hp J hq hS i)
    (W := IsotypicStabilizerTraceR2.space (ambientRepresentation phi p D hp)
      (normal phi) (normalCharacter phi (J.character i)))
    (ρ := IntegralReduction.baseChange (O := ℚ) (k := ℂ) (G := Ambient phi)
      (M := RationalSpace phi p q D hp J hq hS i)
      (rationalExtension phi p q D hp J hq hS i))
    (σ := selectedRepresentation (normal phi) (normalCharacter phi (J.character i))
      (normalCharacter_invariant phi (J.character i) (character_fixed phi p q D hp J hq i))
      (ambientRepresentation phi p D hp))
    (complexificationEquiv phi p q D hp J hq hS i)]
  simpa only [normalCharacter_apply, MulEquiv.symm_apply_apply, normalEquiv_val] using
    selected_restriction (normal phi) (normalCharacter phi (J.character i))
      (normalCharacter_invariant phi (J.character i) (character_fixed phi p q D hp J hq i))
      (ambientRepresentation phi p D hp) (normal_multiplicity phi p q D hp J hq i)
      (normalEquiv phi g)

theorem rationalExtension_irreducible (i : Fin 4) :
    Representation.IsIrreducible (IntegralReduction.baseChange (O := ℚ) (k := ℂ) (G := Ambient phi)
      (M := RationalSpace phi p q D hp J hq hS i)
      (rationalExtension phi p q D hp J hq hS i)) := by
  letI := selected_irreducible (normal phi) (normalCharacter phi (J.character i))
    (normalCharacter_invariant phi (J.character i) (character_fixed phi p q D hp J hq i))
    (ambientRepresentation phi p D hp) (normal_multiplicity phi p q D hp J hq i)
  exact MatchedTensorNormal.isIrreducible_of_character_eq _ _
    (Representation.char_iso (k := ℂ) (G := Ambient phi)
    (V := ℂ ⊗[ℚ] RationalSpace phi p q D hp J hq hS i)
    (W := IsotypicStabilizerTraceR2.space (ambientRepresentation phi p D hp)
      (normal phi) (normalCharacter phi (J.character i)))
    (ρ := IntegralReduction.baseChange (O := ℚ) (k := ℂ) (G := Ambient phi)
      (M := RationalSpace phi p q D hp J hq hS i)
      (rationalExtension phi p q D hp J hq hS i))
    (σ := selectedRepresentation (normal phi) (normalCharacter phi (J.character i))
      (normalCharacter_invariant phi (J.character i) (character_fixed phi p q D hp J hq i))
      (ambientRepresentation phi p D hp))
    (complexificationEquiv phi p q D hp J hq hS i)).symm

def upperCharacter (i : Fin 4) : Irr (Ambient phi) := Irr.ofOrdinary
  (selected (normal phi) (normalCharacter phi (J.character i))
    (normalCharacter_invariant phi (J.character i) (character_fixed phi p q D hp J hq i))
    (ambientRepresentation phi p D hp) (normal_multiplicity phi p q D hp J hq i))

theorem rationalExtension_character (i : Fin 4) (a : Ambient phi) :
    (IntegralReduction.baseChange (O := ℚ) (k := ℂ) (G := Ambient phi)
      (M := RationalSpace phi p q D hp J hq hS i)
      (rationalExtension phi p q D hp J hq hS i)).character a =
      upperCharacter phi p q D hp J hq i a := by
  change _ = (selected (normal phi) (normalCharacter phi (J.character i))
    (normalCharacter_invariant phi (J.character i) (character_fixed phi p q D hp J hq i))
    (ambientRepresentation phi p D hp) (normal_multiplicity phi p q D hp J hq i)).character a
  rw [selected_character, Representation.char_iso (k := ℂ) (G := Ambient phi)
    (V := ℂ ⊗[ℚ] RationalSpace phi p q D hp J hq hS i)
    (W := IsotypicStabilizerTraceR2.space (ambientRepresentation phi p D hp)
      (normal phi) (normalCharacter phi (J.character i)))
    (ρ := IntegralReduction.baseChange (O := ℚ) (k := ℂ) (G := Ambient phi)
      (M := RationalSpace phi p q D hp J hq hS i)
      (rationalExtension phi p q D hp J hq hS i))
    (σ := selectedRepresentation (normal phi) (normalCharacter phi (J.character i))
      (normalCharacter_invariant phi (J.character i) (character_fixed phi p q D hp J hq i))
      (ambientRepresentation phi p D hp))
    (complexificationEquiv phi p q D hp J hq hS i)]

theorem upperCharacter_inl (i : Fin 4) (g : S) :
    upperCharacter phi p q D hp J hq i (SemidirectProduct.inl g) = J.character i g := by
  change (selected (normal phi) (normalCharacter phi (J.character i))
    (normalCharacter_invariant phi (J.character i) (character_fixed phi p q D hp J hq i))
    (ambientRepresentation phi p D hp) (normal_multiplicity phi p q D hp J hq i)).character
      (SemidirectProduct.inl g) = J.character i g
  simpa only [normalCharacter_apply, MulEquiv.symm_apply_apply, normalEquiv_val] using
    selected_extends (normal phi) (normalCharacter phi (J.character i))
      (normalCharacter_invariant phi (J.character i) (character_fixed phi p q D hp J hq i))
      (ambientRepresentation phi p D hp) (normal_multiplicity phi p q D hp J hq i)
      (normalEquiv phi g)

include hS in
theorem upperCharacter_rational (i : Fin 4) (a : Ambient phi) :
    ∃ c : ℚ, upperCharacter phi p q D hp J hq i a = (c : ℂ) :=
  RationalMultiplicityOneExtensionR30.selected_rational (normal phi)
    (normalCharacter phi (J.character i))
    (normalCharacter_invariant phi (J.character i) (character_fixed phi p q D hp J hq i))
    (ambientRepresentation phi p D hp) (normal_multiplicity phi p q D hp J hq i)
    (normal_rational phi p q D hp J hq hS i)
    (ambient_rational phi p D hp) a

end Construction

theorem original_q_ge_three (p f : ℕ) (hprime : Nat.Prime p) (hf : 0 < f)
    (hodd : Odd (p ^ f)) : 3 ≤ p ^ f := by
  have hp := hprime.two_le
  have hpow : p ≤ p ^ f := le_self_pow (by omega : 1 ≤ p) (Nat.ne_of_gt hf)
  obtain ⟨k, hk⟩ := hodd
  omega

section OriginalRationalExtension
variable {S : Type} [Group S] [Fintype S] (phi : MulAut S)
  (p f : ℕ) (hprime : Nat.Prime p) (hf : 0 < f) (hodd : Odd (p ^ f))
  (D : BorelData phi p) (J : SeriesData D (p ^ f)) (hS : BrauerRealisationInput S)

abbrev OriginalRationalSpace (i : Fin 4) := RationalSpace phi p (p ^ f) D
  ((Nat.odd_pow_iff (Nat.ne_of_gt hf)).mp hodd) J
  (original_q_ge_three p f hprime hf hodd) hS i

def originalRationalExtension (i : Fin 4) : Representation ℚ (Ambient phi)
    (OriginalRationalSpace phi p f hprime hf hodd D J hS i) :=
  rationalExtension phi p (p ^ f) D ((Nat.odd_pow_iff (Nat.ne_of_gt hf)).mp hodd) J
    (original_q_ge_three p f hprime hf hodd) hS i

theorem original_rational_extension_extends (i : Fin 4) (g : S) :
    (IntegralReduction.baseChange (O := ℚ) (k := ℂ) (G := Ambient phi)
      (M := OriginalRationalSpace phi p f hprime hf hodd D J hS i)
      (originalRationalExtension phi p f hprime hf hodd D J hS i)).character
        (SemidirectProduct.inl g) = J.character i g :=
  rationalExtension_extends phi p (p ^ f) D _ J _ hS i g

theorem original_rational_extension_irreducible (i : Fin 4) :
    Representation.IsIrreducible (IntegralReduction.baseChange (O := ℚ) (k := ℂ) (G := Ambient phi)
      (M := OriginalRationalSpace phi p f hprime hf hodd D J hS i)
      (originalRationalExtension phi p f hprime hf hodd D J hS i)) :=
  rationalExtension_irreducible phi p (p ^ f) D _ J _ hS i

end OriginalRationalExtension

theorem original_nontrivial {S : Type} [Group S] [Fintype S]
    (phi : MulAut S) (f : ℕ) (hf : 0 < f)
    (A : G2OriginalIsolatedOddR29.FieldRecognition phi (3 * f)) : Nontrivial S := by
  by_contra hn
  letI : Subsingleton S := not_nontrivial_iff_subsingleton.mp hn
  have hp : phi = 1 := MulEquiv.ext (fun _ => Subsingleton.elim _ _)
  have ho := A.order
  rw [hp, orderOf_one] at ho
  omega

/-- The actual full stabilizer and literal trivial lower for the original odd family. -/
def original_realization {S : Type} [Group S] [Fintype S]
    (phi : MulAut S) (p f : ℕ) (hprime : Nat.Prime p) (hf : 0 < f) (hodd : Odd (p ^ f))
    (A : G2OriginalIsolatedOddR29.FieldRecognition phi (3 * f))
    (D : BorelData phi p) (J : SeriesData D (p ^ f))
    (hS : BrauerRealisationInput S) (hA : BrauerRealisationInput (Ambient phi))
    (hH : BrauerRealisationInput (G2OriginalScalarComplementR28.outer phi)) (i : Fin 4) :
    CyclotomicMatchedPairRealization S (J.character i).realization
      (characterStabilizer (J.character i)) := by
  have hp : Odd p := (Nat.odd_pow_iff (Nat.ne_of_gt hf)).mp hodd
  have hq := original_q_ge_three p f hprime hf hodd
  letI := original_nontrivial phi f hf A
  have hc := G2OriginalIsolatedOddR29.centralizer_eq_bot phi (3 * f) A
  exact G2OriginalScalarMatchedPairR28.realization phi (J.character i)
    (upperCharacter phi p (p ^ f) D hp J hq i)
    (upperCharacter_inl phi p (p ^ f) D hp J hq i)
    (upperCharacter_rational phi p (p ^ f) D hp J hq hS i)
    (G2OriginalScalarComplementR28.geometry phi hc) hc hA hH _
    ((G2OriginalIsolatedOddR29.action_image phi (3 * f) A).trans
      (G2OriginalIsolatedOddR29.stabilizer_eq_top phi (3 * f) A (J.character i)
        (character_fixed phi p (p ^ f) D hp J hq i)).symm)

theorem original_lower_field {S : Type} [Group S] [Fintype S]
    (phi : MulAut S) (p f : ℕ) (hprime : Nat.Prime p) (hf : 0 < f) (hodd : Odd (p ^ f))
    (A : G2OriginalIsolatedOddR29.FieldRecognition phi (3 * f))
    (D : BorelData phi p) (J : SeriesData D (p ^ f))
    (hS : BrauerRealisationInput S) (hA : BrauerRealisationInput (Ambient phi))
    (hH : BrauerRealisationInput (G2OriginalScalarComplementR28.outer phi)) (i : Fin 4) :
    (original_realization phi p f hprime hf hodd A D J hS hA hH i).pair.alpha.field = ⊥ :=
  G2OriginalScalarMatchedPairR28.trivialCharacter_field

end Feit.TrialityOriginalIsolatedR32
