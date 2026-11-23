import Feit.E7OrderFourOriginalQuotientConclusionR46
import Feit.E7OrderFourOriginalSingleStabilizersR46
import Feit.E7OrderFourOriginalStabilizersR46
import Feit.E7OrderFourOriginalFaithfulnessR46

/-! All three conclusions of exc:e7-order-four on the SAME two original
series: matched60, split40 with its actual twenty/twenty actor partition,
and twisted20 faithful characters with the original inner-field actor.
The quotient/Jordan/uniform-pairing source derives trace compatibility;
no matched, actor, faithfulness, count or series-bijection output is an input.
Precise original group/source applicability remains explicit, including
the quasisimple proper-normal-subgroup property. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderFourOriginalConclusionR46
open E7DiagonalPrimeLeviR44 EndomorphismFixedPeriodR11 PrimeFieldMatrixCarrier
  NumberField CyclicSemidirectDetectorGeometry SourceCyclicConductorR2
  E7RationalSeriesBasicSetR44 E7OrderThreeOriginalMatchedR44
  E7D4OriginalSelectedJordanR45 E7OrderFourOriginalLabelsR46
  E7D4OriginalFamilyInputsR46 E7D4OriginalAllPairedR46
  E7OrderFourOriginalCensusR46 E7A7OriginalFamilyR44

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


include hp hodd hF hE hiota hprime hstable hcentral htheta hgate hLang horder hrange hm in
theorem original_order_four_conclusions
    [(OriginalS sigma r hr).Normal]
    (hnonabelian : ¬ IsMulCommutative (OriginalS sigma r hr))
    (hsplit : (OriginalD sigma r hr).IsComplement' (Subgroup.zpowers (originalField sigma r hr)))
    {jdC jdD jdU jdW : Type}
  [CommGroup jdC] [Group jdD]
  [Group jdU] [Finite jdU] [Group jdW]
  (jdIota : jdC →* jdD) (jdSigma : MulAut jdC) (jdF : MulAut jdD)
  (jdHcentral : ∀ c d, Commute (jdIota c) d)
  (jdS jdR : jdD) (jdHs4 : jdS ^ 4 = 1) (jdHr : jdR * jdS ^ 3 * jdR⁻¹ = jdS) (jdHrF : jdF jdR = jdR)
  (jdJ : JordanSource (U := jdU) (W := jdW) (I := SplitLabel) jdIota jdSigma jdF jdS (OriginalS0 sigma r hr))
  (jdWeyl : ℕ → jdW)
  (jdHprojection : ∀ m i w,
    jdJ.projection (jdJ.conjugationLabel (jdS ^ (2 * m + 1)) (selectedInverter jdR m) i) w =
      jdJ.projection i (jdWeyl m * w * (jdWeyl m)⁻¹))

    (jdFieldLabel : Equiv.Perm SplitLabel)
  (jdHfieldCharacter : ∀ i h, jdJ.character jdS i ((originalAutomorphism sigma r hr) h) =
    jdJ.character (jdS ^ p) (jdFieldLabel i) h)
  (jdFieldWeyl : jdW)
  (jdHfieldProjection : ∀ i w, jdJ.projection (jdFieldLabel i) w =
    jdJ.projection i (jdFieldWeyl * w * jdFieldWeyl⁻¹))

    
  (jdHJ : Function.Injective (jdJ.character jdS))
  (jdEpsilon : (OriginalD sigma r hr) ⧸ (OriginalS0 sigma r hr) →* ℂˣ) (jdHepsilon : jdEpsilon ≠ 1)
  (jdHindex : Nat.card ((OriginalD sigma r hr) ⧸ (OriginalS0 sigma r hr)) = 2)
  (jdC0 : jdC) (jdHc : jdSigma jdC0 = jdC0) (jdHline : jdJ.quotientLine jdC0 jdHc = jdEpsilon)
  (jdNw : jdD) (jdHnw : jdF jdNw = jdNw) (jdHswap : jdNw * jdS * jdNw⁻¹ = jdIota jdC0 * jdS)
  (jdHcomponent : ∀ i w,
    jdJ.projection (jdJ.conjugationLabel jdS jdNw i) w = jdJ.projection (component i) w)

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
    (hcentralizer : Subgroup.centralizer (OriginalS sigma r hr : Set (OriginalA sigma r hr)) = ⊥)
    (hfull : Function.Surjective (conjugationAction (OriginalS sigma r hr)))
    (coverN : UniversalPerfectCentralCover N (OriginalS sigma r hr))
    (hS : Subgroup.center (OriginalS sigma r hr) = ⊥)

    (zN : Subgroup.center N)
    (split : SignedSource N zN SplitLabel component)
    (twisted : SignedSource N zN TwistedLabel id)
    (hsplitT : split.family.jdT = 1) (v mT : ℕ) (hmT : Odd mT)
    (hcardT : Nat.card twisted.Fscalarˣ = 2 ^ (v + 1) * mT)
    (htwistedT : orderOf twisted.family.jdT = 2 ^ (v + 2))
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
      (OriginalS0 sigma r hr).subtype (coverInto sigma r hr coverN n))
    (hzN : zN ≠ 1)
    (hproperNormal : ∀ K : Subgroup N, K.Normal → K ≠ ⊤ → K ≤ Subgroup.center N) :

    Nat.card split.series = 40 ∧ Nat.card twisted.series = 20 ∧
    Disjoint split.series twisted.series ∧
    (∀ chi ∈ split.series ∪ twisted.series,
      ∃ Q : CyclotomicMatchedPairRealization N chi.realization chi.realization.automorphismStabilizer,
        Q.pair.alpha.field = cyclotomicField (torusOrder p * p)) ∧
    (∀ chi : split.series, chi.val.realization.centralCharacter = 1) ∧
    (∀ chi : twisted.series, Function.Injective chi.val.realization.representation) ∧
    Disjoint (originalSeries split.family.jdEmbedding (pairedSeries split.family.componentSource))
      (originalSeries split.family.jdEmbedding (singleSeries split.family.componentSource)) ∧
    originalSeries split.family.jdEmbedding (pairedSeries split.family.componentSource) ∪
      originalSeries split.family.jdEmbedding (singleSeries split.family.componentSource) = split.series ∧
    Nat.card (originalSeries split.family.jdEmbedding (pairedSeries split.family.componentSource)) = 20 ∧
    Nat.card (originalSeries split.family.jdEmbedding (singleSeries split.family.componentSource)) = 20 ∧
    (∀ chi ∈ originalSeries split.family.jdEmbedding (pairedSeries split.family.componentSource),
      CyclicAutomorphismAmbient.characterStabilizer chi =
        (CyclicLiftSourceTransportR14.action split.family.phi).range) ∧
    (∀ chi ∈ originalSeries split.family.jdEmbedding (singleSeries split.family.componentSource),
      CyclicAutomorphismAmbient.characterStabilizer chi = ⊤) ∧
    (∀ chi ∈ twisted.series, CyclicAutomorphismAmbient.characterStabilizer chi =
      (CyclicLiftSourceTransportR14.action twisted.family.phi).range) := by
  have hMatched := E7OrderFourOriginalQuotientConclusionR46.original_all60_from_quotient
      p hp hodd hF hE sigma r hr C iota hiota hprime hstable T0 hT hcentral thetaT htheta
      hgate hLang horder a m hrange hm hnonabelian hsplit
      jdIota jdSigma jdF jdHcentral jdS jdR jdHs4 jdHr jdHrF jdJ jdWeyl jdHprojection
      jdFieldLabel jdHfieldCharacter jdFieldWeyl jdHfieldProjection
      jdHJ jdEpsilon jdHepsilon jdHindex jdC0 jdHc jdHline jdNw jdHnw jdHswap jdHcomponent
      Kchar hA hD hB residue hpublished hCE hcentralizer hfull coverN hS
    zN split twisted hsplitT v mT hmT hcardT htwistedT hsplitPrime htwistedPrime
    q hq projection hinjective pairing hregular hadjoint hseries hdiagram
  have hSourceTrace : ∀ i x,
      split.family.jdJ.character (split.family.jdIota split.family.jdT * split.family.jdY)
        (singleLabel i) (split.family.jdM.subtype x) =
      jdJ.character jdS (singleLabel i)
        (coverInto sigma r hr coverN (split.family.jdEmbedding.symm x)) := by
    intro i x
    exact E7D4OriginalAdjointAlignmentR46.original_cover_trace q hq
      (split.family.jdJ.character (split.family.jdIota split.family.jdT * split.family.jdY)) (jdJ.character jdS) projection hinjective pairing
      hregular hadjoint hseries split.family.jdM split.family.jdEmbedding
      (OriginalS0 sigma r hr) (coverInto sigma r hr coverN) hdiagram (singleLabel i) x
  have hSingle := E7OrderFourOriginalSingleStabilizersR46.original_single_stabilizers
      p hp hodd hF hE sigma r hr C iota hiota hprime hstable T0 hT hcentral thetaT htheta
      hgate hLang horder a m hrange hm hnonabelian hsplit
      jdIota jdSigma jdF jdHcentral jdS jdR jdHs4 jdHr jdHrF jdJ jdWeyl jdHprojection
      jdFieldLabel jdHfieldCharacter jdFieldWeyl jdHfieldProjection
      jdHJ jdEpsilon jdHepsilon jdHindex jdC0 jdHc jdHline jdNw jdHnw jdHswap jdHcomponent
      Kchar hA hD hB residue hpublished hCE hcentralizer hfull coverN hS
    split.family hSourceTrace
  obtain ⟨hs,ht,hd,_h60,_hsign,_htsign⟩ := original_census60 zN split.signSource
    twisted.signSource hsplitT v mT hmT hcardT htwistedT
  obtain ⟨hpart,hunion,hp20,hs20⟩ :=
    original_split_partition_on_group split.family.componentSource split.family.jdEmbedding
  refine ⟨hs,ht,hd,hMatched.2,?_,?_,hpart,hunion,hp20,hs20,?_,hSingle,?_⟩
  · exact E7OrderFourOriginalFaithfulnessR46.original_split_trivial_center
      zN hzN split.family.hZ split.signSource hsplitT
  · exact E7OrderFourOriginalFaithfulnessR46.original_twisted_faithful
      zN hzN split.family.hZ twisted.signSource v mT hmT hcardT htwistedT hproperNormal
  · intro chi hchi
    exact ((E7OrderFourOriginalStabilizersR46.original_split_paired_stabilizers
      split.family).2 chi hchi).2
  · intro chi hchi
    exact ((E7OrderFourOriginalStabilizersR46.original_twisted_stabilizers
      twisted.family).2 chi hchi).2

end Feit.E7OrderFourOriginalConclusionR46
