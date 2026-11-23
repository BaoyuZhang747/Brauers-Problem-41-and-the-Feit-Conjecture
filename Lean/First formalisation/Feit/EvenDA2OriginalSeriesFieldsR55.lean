import Feit.EvenDA2CohomologicalAllLabelsR55
import Feit.EvenDTrialityA2FieldsR44

/-! Apply the retained original three-label field deductions to the same
cohomological A2 construction. Both torus parameters are restrictions of the
same central line on the lower Levi. Upper rationality, the lower third
cyclotomic field and all three field inclusions are derived, not inputs.
Original series/Galois covariance, parameter identification, index-three
geometry and full-actor population remain INTERNAL application obligations.
This is split-D graph triality, not the twisted 3D4 family. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.EvenDA2OriginalSeriesFieldsR55
open ClassicalCompactSupportInterfaceR8 F4EqualTorusStabilizerR35
open EvenDRightTorusProjectorR44 IsotypicStabilizerTraceR2
open EvenDOriginalBranchEmbeddingR46 EvenDTrialityA2InvarianceR44
open EvenDTrialityA2FieldsR44 (line line_apply)

private theorem restricted_line_field {G T : Type} [Group G] [Group T]
    [Finite G] [Finite T] (lam : G →* ℂˣ) (i : T →* G) :
    (line (lam.comp i)).field ≤ (line lam).field := by
  change characterField (fun t => line (lam.comp i) t) ≤
    characterField (fun g => line lam g)
  apply characterField_le_iff.mpr
  intro t
  simpa only [line_apply, MonoidHom.comp_apply] using
    mem_characterField (fun g => line lam g) (i t)

/-- Exact fields and parameter restrictions for the same original labels. -/
theorem original_fields {S L TU TL : Type} [Group S] [Group L]
    [Group TU] [Group TL] [Finite S] [Finite L] [Finite TU] [Finite TL]
    (q delta : ℤ) (hq : 2 ≤ q) (hdelta : delta = 1 ∨ delta = -1)
    (chi : Label → Irr S) (beta : Label → Irr L)
    (hdegreeBeta : ∀ l, ((beta l).degree : ℤ) = degree q delta l)
    (scale : ℚ) (hscale : scale ≠ 0)
    (hdegreeChi : ∀ l, ((chi l).degree : ℚ) = scale * (degree q delta l : ℚ))
    (hGU : BrauerRealisationInput S) (hGL : BrauerRealisationInput L)
    (hGalUpper : ∀ sigma l, Irr.galoisConjugate hGU sigma (chi l) ∈ Set.range chi)
    (lam : L →* ℂˣ) (horder : orderOf lam = 3)
    (series : (L →* ℂˣ) → Set (Irr L))
    (hlabels : series lam = Set.range beta)
    (hdisjoint : ∀ eta theta rho, rho ∈ series eta → rho ∈ series theta → eta = theta)
    (hcovariance : ∀ sigma l, Irr.galoisConjugate hGL sigma (beta l) ∈
      series (LinearCharacterGalois.coefficient sigma lam))
    (etaU : Irr TU) (etaL : Irr TL) (iU : TU →* L) (iL : TL →* L)
    (hEtaU : etaU = line (lam.comp iU)) (hEtaL : etaL = line (lam.comp iL)) :
    ∀ l, (chi l).field = ⊥ ∧ (beta l).field = cyclotomicField 3 ∧
      etaU.field ≤ (beta l).field ∧ etaL.field ≤ (beta l).field := by
  have hdegreeBetaQ : ∀ l, ((beta l).degree : ℚ) = (1 : ℚ) * (degree q delta l : ℚ) := by
    intro l
    simp only [one_mul]
    exact_mod_cast hdegreeBeta l
  intro l
  have hupper := EvenDTrialityA2FieldsR44.upper_field_eq_bot
    q delta hq hdelta chi scale hscale hdegreeChi hGU hGalUpper l
  have hlower := EvenDTrialityA2FieldsR44.lower_field_eq_line
    q delta hq hdelta beta 1 one_ne_zero hdegreeBetaQ hGL
    lam series hlabels hdisjoint hcovariance l
  have hthird := EvenDTrialityA2FieldsR44.lower_field_eq_third_cyclotomic
    q delta hq hdelta beta 1 one_ne_zero hdegreeBetaQ hGL
    lam series hlabels hdisjoint hcovariance horder l
  refine ⟨hupper, hthird, ?_, ?_⟩
  · rw [hEtaU, hlower]
    exact restricted_line_field lam iU
  · rw [hEtaL, hlower]
    exact restricted_line_field lam iL

variable {S B TU TL : Type} [Group S] [Group B] [CommGroup TU] [CommGroup TL]
  [Finite S] [Finite B] [Finite TU] [Finite TL]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S) = a z m)
  (cU : B →* MulAut TU) (cL : B →* MulAut TL)
  (etaU : Irr TU) (etaL : Irr TL)
  (hetaU : ∀ z t, etaU (cU z t) = etaU t)
  (hetaL : ∀ z t, etaL (cL z t) = etaL t)
  {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
  (hp : p.Prime) (C : PublishedCompactSupport k p) (hInt : IntegerTraceInput C)
  (XU XL : Geometry k) (ell : CoefficientPrime p)
  (actionU : Carrier a cU →* CategoryTheory.Aut XU.obj)
  (actionL : Carrier b cL →* CategoryTheory.Aut XL.obj)

local instance : Fintype TU := Fintype.ofFinite _
local instance : Fintype TL := Fintype.ofFinite _
local instance : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
local instance : Finite (M ⋊[b] B) :=
  Finite.of_equiv (M × B) SemidirectProduct.equivProd.symm

include hab hetaU hetaL hp hInt in
/-- The same all-label conclusion with the three field assumptions discharged. -/
theorem original_all_three_labels
    (hdegreeU : etaU.degree = 1) (hdegreeL : etaL.degree = 1)
    (RU : VirtualCharacter S) (RL : VirtualCharacter M)
    (hDLU : ∀ n : S, (Nat.card TU : ℂ)⁻¹ * ∑ t : TU, etaU t *
      eulerTrace C XU ell actionU (SemidirectProduct.inl (n,t)) =
        VirtualCharacter.character RU n)
    (hDLL : ∀ m : M, (Nat.card TL : ℂ)⁻¹ * ∑ t : TL, etaL t *
      eulerTrace C XL ell actionL (SemidirectProduct.inl (m,t)) =
        VirtualCharacter.character RL m)
    (chi : Label → Irr S) (beta : Label → Irr M)
    (epsilon q delta : ℤ) (hepsilon : epsilon * epsilon = 1)
    (hq : 2 ≤ q) (hdelta : delta = 1 ∨ delta = -1)
    (hdegreeBeta : ∀ l, ((beta l).degree : ℤ) = degree q delta l)
    (scale : ℚ) (hscale : scale ≠ 0)
    (hdegreeChi : ∀ l, ((chi l).degree : ℚ) = scale * (degree q delta l : ℚ))
    (hseriesChi : ∀ z l, Irr.domainConjugate (a z) (chi l) ∈ Set.range chi)
    (hseriesBeta : ∀ z l, Irr.domainConjugate (b z) (beta l) ∈ Set.range beta)
    (hsupport : RL.support ⊆ {beta .trivial, beta .middle, beta .steinberg})
    (htrivial : RL (beta .trivial) = 1) (hsteinberg : RL (beta .steinberg) = delta)
    (hdegreeRL : VirtualCharacter.degree RL = delta * (q+delta) * (q^2+delta*q+1))
    (htrans : ∀ l, RU (chi l) = epsilon * RL (beta l))
    (Actor : Subgroup ((S ⋊[a] B) ⧸ EvenDOriginalAmbientFibreR44.normal a))
    (hindex : Actor.index = 3)
    (G2 : EvenDOriginalPreimageSourceR48.Source
      (EvenDOriginalAmbientFibreR44.normal a) (EvenDOriginalAmbientFibreR44.lower a M b hab)
      Actor (EvenDOriginalVirtualMatchedR44.upper a (chi .middle))
      (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab (beta .middle)))
    (hproper : M ≠ ⊤) (hcentre : Subgroup.center S = ⊥)
    (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z = 1)
    (hfull : ∀ l, ∀ f : fullAmbient (chi l), ∃ n : S, ∃ z : B,
      f.val = MulAut.conj n * a z)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G)
    (hGalUpper : ∀ sigma l, Irr.galoisConjugate (hBrauer S) sigma (chi l) ∈ Set.range chi)
    (lam : M →* ℂˣ) (horder : orderOf lam = 3)
    (series : (M →* ℂˣ) → Set (Irr M))
    (hlabels : series lam = Set.range beta)
    (hdisjoint : ∀ eta theta rho, rho ∈ series eta → rho ∈ series theta → eta = theta)
    (hcovariance : ∀ sigma l, Irr.galoisConjugate (hBrauer M) sigma (beta l) ∈
      series (LinearCharacterGalois.coefficient sigma lam))
    (iU : TU →* M) (iL : TL →* M)
    (hEtaU : etaU = line (lam.comp iU)) (hEtaL : etaL = line (lam.comp iL)) :
    ∀ l, ∃ P : CyclotomicMatchedPairRealization S (chi l).realization (fullAmbient (chi l)),
      ∃ f : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
        (∀ m, P.normalEquiv ⟨(f m).val, (f m).property.1⟩ = (m : S)) ∧
        (∀ m, P.pair.alpha.character (f m) = (beta l).realization.character m) ∧
        P.pair.alpha.field = (beta l).field := by
  have hf := original_fields q delta hq hdelta chi beta hdegreeBeta scale hscale
    hdegreeChi (hBrauer S) (hBrauer M) hGalUpper lam horder series hlabels
    hdisjoint hcovariance etaU etaL iU iL hEtaU hEtaL
  have hfields : ∀ l, (chi l).field ≤ (beta l).field := by
    intro l
    rw [(hf l).1]
    exact bot_le
  exact EvenDA2CohomologicalAllLabelsR55.original_all_three_labels
    a M b hab cU cL etaU etaL hetaU hetaL hp C hInt XU XL ell actionU actionL
    hdegreeU hdegreeL RU RL hDLU hDLL chi beta epsilon q delta hepsilon hq hdelta
    hdegreeBeta scale hscale hdegreeChi hseriesChi hseriesBeta hsupport htrivial
    hsteinberg hdegreeRL htrans (fun l => (hf l).2.2.1) (fun l => (hf l).2.2.2)
    Actor hindex G2 hproper hcentre houter hfields hfull hBrauer

end Feit.EvenDA2OriginalSeriesFieldsR55
