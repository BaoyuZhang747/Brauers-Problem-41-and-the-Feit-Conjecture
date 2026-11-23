import Feit.E7D4OriginalQuotientConclusionR46
import Feit.E7D4OriginalProjectionActionR50
import Feit.E7FixedOriginalCoordinatesR50
import Feit.E7OrderSixOriginalOddFieldFormsR50
import Feit.E7A7OriginalCentralFaithfulnessR44

/-! All three displayed D4-toral conclusions on the SAME split and twisted
series. Canonical fixed-group coordinates derive the cover, complement,
full action and centralizer. Scalar-product covariance on the actual full
unipotent family derives selected and field projections; the same actual
component pullback and graph-two labels derive its projection. No uniform
expansion of every D4 unipotent character is assumed. The primitive scalar
and finite-field cardinality derive its form parameters. The actual R46
all98 theorem and original central-sign census supply the final result,
with faithfulness asserted only on the centre. Exact three-J, Frobenius
coset, root-action, regular quotient, direct CE and source applications
remain explicit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7D4OriginalSourceConclusionR50
open E7DiagonalPrimeLeviR44 EndomorphismFixedPeriodR11 PrimeFieldMatrixCarrier
  NumberField CyclicSemidirectDetectorGeometry SourceCyclicConductorR2
  E7RationalSeriesBasicSetR44 E7OrderThreeOriginalMatchedR44
  E7D4OriginalSelectedJordanR45 E7D4OriginalLabelActionR45
  E7D4OriginalFamilyInputsR46 E7D4OriginalAllPairedR46
  E7D4OriginalCentralCensusR45 E7A7OriginalFamilyR44

variable {F E X N : Type} [Field F] [Field E] [Algebra F E] [Group X]
  [Finite F] [Finite E] [Group N] [Fintype N]
  (p : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
  (hF : Nat.card F = p) (hE : Nat.card E = p ^ 2)
  (sigma : X →* X) (r : ℕ) (hr : 0 < r) [Finite (fixed sigma r)]
  (C : Subgroup X) (iota : Levi F →* C) (hiota : Function.Injective iota)
  (hprime : ∀ x : Levi F, sigma (iota x : X) = iota x)
  (hstable : ∀ c : C, sigma (c : X) ∈ C)
  (T0 : Subgroup X) [IsMulCommutative T0] (hT : T0 ≤ fixed sigma r)
  (hcentral : ∀ c : C, ∀ t : T0, Commute (c : X) (t : X))
  (thetaT : MulAut T0) (htheta : ∀ t : T0, (thetaT t : X) = sigma (t : X))
  (hgate : commutator (fixed sigma r) ⊔ (Subgroup.inclusion hT).range = ⊤)
  [Group.IsPerfect ↥(C ⊓ fixed sigma r : Subgroup X)]
  (hLang : ∀ n : C, ∃ b : C, (b : X)⁻¹ * sigma^[r] (b : X) = (n : X)⁻¹)
  (horder : orderOf (automorphism sigma r hr) = r)
  (a m : ℕ) (hrange : r = 2 ^ a * m) (hm : Odd m)


local instance : Fintype (fixed sigma r) := Fintype.ofFinite _
local instance : Fintype (commutator (fixed sigma r)) := Fintype.ofFinite _
local instance : (OriginalS sigma r hr).Normal :=
  E7FixedOriginalCoordinatesR50.derived_normal (automorphism sigma r hr)

include hp hodd hF hE hiota hprime hstable hcentral htheta hgate hLang horder hrange hm in
theorem original_d4_from_original_sources
    (hnonabelian : ¬ IsMulCommutative (commutator (fixed sigma r)))
    (Ccover : UniversalPerfectCentralCover N (commutator (fixed sigma r)))
    (hScenter : Subgroup.center (commutator (fixed sigma r)) = ⊥)
    (deltaS : MulAut (commutator (fixed sigma r))) (diagonalD : fixed sigma r)
    (hDiagonal : ∀ s : commutator (fixed sigma r),
      diagonalD * (s : fixed sigma r) * diagonalD⁻¹ = (deltaS s : fixed sigma r))
    (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm
      (E7MixedOriginalCanonicalActorR50.phiS (automorphism sigma r hr)) deltaS)
    (hfaithful : Function.Injective
      (E7FixedOriginalCoordinatesR50.naturalAction (automorphism sigma r hr)))
    {jdC jdD jdU jdW : Type}
  [CommGroup jdC] [Group jdD]
  [Group jdU] [Finite jdU] [Group jdW]
  (jdIota : jdC →* jdD) (jdSigma : MulAut jdC) (jdF : MulAut jdD)
  (jdHcentral : ∀ c d, Commute (jdIota c) d)
  (jdS jdR : jdD) (jdHs4 : jdS ^ 4 = 1) (jdHr : jdR * jdS ^ 3 * jdR⁻¹ = jdS) (jdHrF : jdF jdR = jdR)
  (jdJ : JordanSource (U := jdU) (W := jdW) (I := SplitLabel) jdIota jdSigma jdF jdS (OriginalS0 sigma r hr))
    (jdFieldLabel : Equiv.Perm SplitLabel)
  (jdHfieldCharacter : ∀ i h, jdJ.character jdS i ((originalAutomorphism sigma r hr) h) =
    jdJ.character (jdS ^ p) (jdFieldLabel i) h)
  (projectionSource : E7D4OriginalProjectionActionR50.Source jdJ jdR jdFieldLabel)

  (jdHJ : Function.Injective (jdJ.character jdS))
  (jdEpsilon : (OriginalD sigma r hr) ⧸ (OriginalS0 sigma r hr) →* ℂˣ) (jdHepsilon : jdEpsilon ≠ 1)
  (jdHindex : Nat.card ((OriginalD sigma r hr) ⧸ (OriginalS0 sigma r hr)) = 2)
  (jdC0 : jdC) (jdHc : jdSigma jdC0 = jdC0) (jdHline : jdJ.quotientLine jdC0 jdHc = jdEpsilon)
  (jdNw : jdD) (jdHnw : jdF jdNw = jdNw) (jdHswap : jdNw * jdS * jdNw⁻¹ = jdIota jdC0 * jdS)
  (componentPoints : jdU ≃ jdU)
  (hcomponentActual : ∀ i x,
    jdJ.unipotent (jdJ.conjugationLabel jdS jdNw i) (componentPoints x) = jdJ.unipotent i x)
  (hcomponentLabels : ∀ i x,
    jdJ.unipotent (component i) (componentPoints x) = jdJ.unipotent i x)

    (Kchar : IntermediateField ℚ ℂ) [NumberField Kchar]
    (hA : BrauerRealisationInput (OriginalA sigma r hr))
    (hD : BrauerRealisationInput (OriginalD sigma r hr))
    (hB : BrauerRealisationInput (overgroup (OriginalD sigma r hr)
      (originalField sigma r hr) (2 ^ a)))
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell → ell ≠ p →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
        (residue ell hell).NavarroStableTraceInput (OriginalD sigma r hr))
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell → ell ≠ p →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis (OriginalD sigma r hr) (residue ell hell) Kchar (Set.range (jdJ.character jdS)))

    (zN : Subgroup.center N)
    (split : SignedSource N zN SplitLabel component)
    (twisted : SignedSource N zN TwistedLabel id)
    (hsplitT : split.family.jdT = 1)
    (hcardScalar : Nat.card twisted.Fscalarˣ = p ^ r - 1)
    (hprimitiveScalar : IsPrimitiveRoot (twisted.family.jdT : twisted.family.jdK)
      (2 ^ ((p ^ r - 1).factorization 2 + 1)))
    (hsplitPrime : split.family.p = p) (htwistedPrime : twisted.family.p = p)
    (q : split.family.jdH →* OriginalD sigma r hr) (hq : Function.Surjective q)
    {Wpair : Type} (projection : SplitLabel → Wpair → ℂ)
    (hinjective : Function.Injective projection)
    (pairing : Irr split.family.jdH → Wpair → ℂ)
    (hregular : ∀ i, pairing (split.family.jdJ.character (split.family.jdIota split.family.jdT * split.family.jdY) i) = projection i)
    (hadjoint : ∀ i, pairing (Irr.ofOrdinary
      ((jdJ.character jdS i).realization.pullback q hq)) = projection i)
    (hseries : ∀ i, ∃ j, split.family.jdJ.character (split.family.jdIota split.family.jdT * split.family.jdY) j =
      Irr.ofOrdinary ((jdJ.character jdS i).realization.pullback q hq))
    (hdiagram : ∀ n, q (split.family.jdM.subtype (split.family.jdEmbedding n)) =
      (OriginalS0 sigma r hr).subtype (coverInto sigma r hr
        (E7FixedOriginalCoordinatesR50.modelCover (automorphism sigma r hr) Ccover hScenter) n))
    (hzN : zN ≠ 1) :

    Nat.card split.series = 58 ∧ Nat.card twisted.series = 40 ∧
    Disjoint split.series twisted.series ∧
    Nat.card (split.series ∪ twisted.series : Set (Irr N)) = 98 ∧
    (∀ chi ∈ split.series ∪ twisted.series,
      Nonempty (CyclotomicMatchedPairRealization N chi.realization chi.realization.automorphismStabilizer)) ∧
    (∀ chi : split.series, chi.val.realization.centralCharacter = 1) ∧
    (∀ chi : twisted.series, Function.Injective
      (chi.val.realization.representation.comp (Subgroup.center N).subtype)) := by
  classical
  let ph := automorphism sigma r hr
  let eS := E7FixedOriginalCoordinatesR50.derivedEquiv ph
  let coverN := E7FixedOriginalCoordinatesR50.modelCover ph Ccover hScenter
  have hNC : ¬ IsMulCommutative (OriginalS sigma r hr) := by
    intro hc
    letI : IsMulCommutative (E7FixedOriginalCoordinatesR50.derived ph) := hc
    apply hnonabelian
    refine ⟨⟨fun x y => eS.injective ?_⟩⟩
    rw [map_mul, map_mul, mul_comm' (eS x) (eS y)]
  have hsplit := E7FixedOriginalCoordinatesR50.split_complement ph
  have hcentralizer := E7FixedOriginalCoordinatesR50.original_centralizer ph hfaithful
  have hfull := E7FixedOriginalCoordinatesR50.original_full_action ph deltaS diagonalD hDiagonal hform
  have hS := E7FixedOriginalCoordinatesR50.derived_center ph hScenter
  let jdWeyl := projectionSource.selectedWeyl
  have jdHprojection := E7D4OriginalProjectionActionR50.original_selected_projection
    jdJ jdR jdFieldLabel projectionSource
  let jdFieldWeyl := projectionSource.fieldWeyl
  have jdHfieldProjection := E7D4OriginalProjectionActionR50.original_field_projection
    jdJ jdR jdFieldLabel projectionSource
  have jdHcomponent := E7D4OriginalProjectionActionR50.original_component_projection
    jdJ jdNw component componentPoints hcomponentActual hcomponentLabels
  have hqPow : 1 < p ^ r := one_lt_pow' hp.one_lt hr.ne'
  have hqOdd : Odd (p ^ r) := hodd.pow
  obtain ⟨v, mT, hmT, hcardT, htwistedT⟩ :=
    E7OrderSixOriginalOddFieldFormsR50.original_form_parameters
      (p ^ r) 1 ((p ^ r - 1).factorization 2) (Nat.card twisted.Fscalarˣ)
      hqPow hqOdd (by decide) rfl (by simpa only [pow_one] using hcardScalar)
      (MonoidHom.id twisted.family.jdKˣ) Function.injective_id
      twisted.family.jdT hprimitiveScalar twisted.family.jdT rfl
  have hMatched :=
    E7D4OriginalQuotientConclusionR46.original_all98_from_quotient
      p hp hodd hF hE sigma r hr C iota hiota hprime hstable T0 hT hcentral thetaT htheta
      hgate hLang horder a m hrange hm hNC hsplit
      jdIota jdSigma jdF jdHcentral jdS jdR jdHs4 jdHr jdHrF jdJ jdWeyl jdHprojection
      jdFieldLabel jdHfieldCharacter jdFieldWeyl jdHfieldProjection
      jdHJ jdEpsilon jdHepsilon jdHindex jdC0 jdHc jdHline jdNw jdHnw jdHswap jdHcomponent
      Kchar hA hD hB residue hpublished hCE hcentralizer hfull coverN hS
    zN split twisted hsplitT v mT hmT hcardT htwistedT hsplitPrime htwistedPrime
    q hq projection hinjective pairing hregular hadjoint hseries hdiagram
  obtain ⟨hs, ht, hd, h98, hpositive, hnegative⟩ :=
    E7D4OriginalCentralCensusR45.original_census98 zN split.signSource twisted.signSource
      hsplitT v mT hmT hcardT htwistedT
  refine ⟨hs, ht, hd, h98, ?_, ?_, ?_⟩
  · intro chi hchi
    obtain ⟨Q, _⟩ := hMatched.2 chi hchi
    exact ⟨Q⟩
  · intro chi
    apply E7A7OriginalCentralFaithfulnessR44.trivial_center_of_positive
      chi.val.realization split.family.hZ zN hzN
    apply Units.ext
    rw [chi.val.realization.centralCharacter_coe_eq_character_div_degree,
      chi.val.realization_character]
    simpa only [Irr.apply_one, Irr.degree, Units.val_one] using hpositive chi
  · intro chi
    apply E7A7OriginalCentralFaithfulnessR44.faithful_center_of_negative
      chi.val.realization split.family.hZ zN hzN
    apply Units.ext
    rw [chi.val.realization.centralCharacter_coe_eq_character_div_degree,
      chi.val.realization_character]
    simpa only [Irr.apply_one, Irr.degree, Units.coe_neg_one] using hnegative chi

set_option pp.maxSteps 20000 in
#check _root_.Feit.E7D4OriginalSourceConclusionR50.original_d4_from_original_sources
end Feit.E7D4OriginalSourceConclusionR50
