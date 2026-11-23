import Feit.EvenDA2OriginalSeriesFieldsR55
import Feit.EvenDOriginalProjectionCoverR55

/-! Apply the original A2 series/central-line construction to the prescribed
ordinary character on its actual universal cover. The model-cover map is
derived through the actual cover projection, and all three field inclusions
are derived from the same original series. Trivial multiplier applicability
is the precise characteristic-two D scope, excluding D4(2); no odd-q claim.
Actual model, parameter, geometry and full-actor population remain INTERNAL. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.EvenDA2OriginalSeriesCoverR55
open ClassicalCompactSupportInterfaceR8 F4EqualTorusStabilizerR35
open EvenDRightTorusProjectorR44 IsotypicStabilizerTraceR2
open EvenDOriginalBranchEmbeddingR46 EvenDTrialityA2InvarianceR44
open EvenDTrialityA2FieldsR44 (line)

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
theorem prescribed_cover_clause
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
    (hEtaU : etaU = line (lam.comp iU)) (hEtaL : etaL = line (lam.comp iL))
    (l : Label) (simple : NonabelianFiniteSimpleGroup.{0})
    (cover : FiniteUniversalCover simple)
    (hM : FixedCoverDerivedR36.TrivialMultiplierInput simple.Carrier)
    (model : S ≃* simple.Carrier)
    (rho : OrdinaryIrreducibleCharacter cover.Carrier)
    (htrace : ∀ x, chi l x =
      (EvenDOriginalProjectionCoverR55.modelOrdinary simple cover hM model rho).character x)
    (Bout : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (_hnil : Group.IsNilpotent Bout)
    (hB : Bout ≤ rho.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier rho
      (Bout.comap (outerAutomorphismMap cover.Carrier))) := by
  obtain ⟨P, em, hcoord, hlower, hfield⟩ :=
    EvenDA2OriginalSeriesFieldsR55.original_all_three_labels
      a M b hab cU cL etaU etaL hetaU hetaL hp C hInt XU XL ell actionU actionL
      hdegreeU hdegreeL RU RL hDLU hDLL chi beta epsilon q delta hepsilon hq hdelta
      hdegreeBeta scale hscale hdegreeChi hseriesChi hseriesBeta hsupport htrivial
      hsteinberg hdegreeRL htrans Actor hindex G2 hproper hcentre houter hfull
      hBrauer hGalUpper lam horder series hlabels hdisjoint hcovariance iU iL hEtaU hEtaL l
  let e := EvenDOriginalProjectionCoverR55.modelCoverEquiv simple cover hM model
  have ht : ∀ x, (chi l).realization.character x = rho.character (e x) := by
    simpa only [Irr.realization_character,
      EvenDOriginalProjectionCoverR55.modelOrdinary_character] using htrace
  have hs : fullAmbient (chi l) = (chi l).realization.automorphismStabilizer :=
    SourceConstituentConclusionAssemblyR6.automorphisms_eq_realization_stabilizer (chi l)
  have ha : (fullAmbient (chi l)).map (MulAut.congr e).toMonoidHom =
      rho.automorphismStabilizer := by
    rw [hs]
    exact TypeASourceTransportR43.stabilizer_map_of_trace rho e ht
  let P0 := TypeASourceTransportR43.onEquiv P rho e ht _ ha
  exact ⟨TypeASourceTransportR43.restrictAction P0
    (Bout.comap (outerAutomorphismMap cover.Carrier))
    ((rho.outer_subgroup_le_stabilizer_image_iff Bout).mp hB)
    (TypeASourceTransportR43.inner_mem_outer_preimage Bout)⟩

end Feit.EvenDA2OriginalSeriesCoverR55
