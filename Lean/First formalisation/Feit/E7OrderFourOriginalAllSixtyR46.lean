import Feit.E7D4OriginalAllPairedR46
import Feit.E7OrderFourOriginalAllSingleR46
import Feit.E7OrderFourOriginalSingleSeriesJoinR46
import Feit.E7OrderFourOriginalPairedR46
import Feit.CyclotomicMatchedRealization

/-! Original order-four A3²A1 full-stabilizer conclusion on both rational
forms, with40 and20 actual characters. The same generic source records are
instantiated with the actual50 split labels/factor swap and10 twisted
labels; all character occurrences and the original cover are retained.
This intermediate whole60 theorem exposes the regular/adjoint trace
compatibility. The following raw-quotient caller derives it from the same
ordinary source pairings, rather than assuming a chosen-character match.
No D4-specific label/action interpretation is used. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderFourOriginalAllSixtyR46
open E7DiagonalPrimeLeviR44 EndomorphismFixedPeriodR11 PrimeFieldMatrixCarrier
  NumberField CyclicSemidirectDetectorGeometry SourceCyclicConductorR2
  E7RationalSeriesBasicSetR44 E7OrderThreeOriginalMatchedR44
  E7D4OriginalSelectedJordanR45 E7OrderFourOriginalLabelsR46
  E7D4OriginalAllPairedR46
  E7OrderFourOriginalCensusR46 E7OrderFourOriginalPairedR46 E7A7OriginalFamilyR44

private theorem same_character_matched {N : Type} [Group N]
    (theta : OrdinaryIrreducibleCharacter N) (chi : Irr N)
    (hchi : Irr.ofOrdinary theta = chi) (d : ℕ)
    (Q : CyclotomicMatchedPairRealization N theta theta.automorphismStabilizer)
    (hQ : Q.pair.alpha.field = cyclotomicField d) :
    ∃ R : CyclotomicMatchedPairRealization N chi.realization chi.realization.automorphismStabilizer,
      R.pair.alpha.field = cyclotomicField d := by
  have ht : chi.realization.character = theta.character :=
    chi.realization_character.trans (congrArg Subtype.val hchi).symm
  have hs : theta.automorphismStabilizer = chi.realization.automorphismStabilizer := by
    ext a
    change (∀ n, theta.character (a n) = theta.character n) ↔
      (∀ n, chi.realization.character (a n) = chi.realization.character n)
    rw [ht]
  let R := Q.pair.realizationOfUpperTrace chi.realization
    chi.realization.automorphismStabilizer Q.normalEquiv
    (fun n => (Q.upper_affords_prescribed n).trans (congrFun ht (Q.normalEquiv n)).symm)
    (Q.action_image.trans hs)
  exact ⟨R,hQ⟩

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
theorem original_all60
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
    (hSourceTrace : ∀ i x,
      split.family.jdJ.character (split.family.jdIota split.family.jdT * split.family.jdY)
        (singleLabel i) (split.family.jdM.subtype x) =
      jdJ.character jdS (singleLabel i)
        (coverInto sigma r hr coverN (split.family.jdEmbedding.symm x))) :
    Nat.card (split.series ∪ twisted.series : Set (Irr N)) = 60 ∧
    ∀ chi ∈ split.series ∪ twisted.series,
      ∃ Q : CyclotomicMatchedPairRealization N chi.realization chi.realization.automorphismStabilizer,
        Q.pair.alpha.field = cyclotomicField (torusOrder p * p) := by
  classical
  obtain ⟨rho0,hrho,hrational,hfield,hinj,h20,hmatched⟩ :=
    E7OrderFourOriginalAllSingleR46.original_all20
      p hp hodd hF hE sigma r hr C iota hiota hprime hstable T0 hT hcentral thetaT htheta
      hgate hLang horder a m hrange hm hnonabelian hsplit
      jdIota jdSigma jdF jdHcentral jdS jdR jdHs4 jdHr jdHrF jdJ jdWeyl jdHprojection
      jdFieldLabel jdHfieldCharacter jdFieldWeyl jdHfieldProjection
      jdHJ jdEpsilon jdHepsilon jdHindex jdC0 jdHc jdHline jdNw jdHnw jdHswap jdHcomponent
      Kchar hA hD hB residue hpublished hCE hcentralizer hfull coverN hS
  have heq : originalSeries split.family.jdEmbedding (singleSeries split.family.componentSource) =
      Set.range (fun i => Irr.ofOrdinary
        ((rho0 i).pullback (coverInto sigma r hr coverN) (coverInto_surjective sigma r hr coverN))) :=
    E7OrderFourOriginalSingleSeriesJoinR46.original_adjoint_single_series
      split.family.componentSource split.family.jdEmbedding (OriginalS0 sigma r hr)
      (jdJ.character jdS) (coverInto sigma r hr coverN) (coverInto_surjective sigma r hr coverN)
      rho0 hrho hSourceTrace
  obtain ⟨_,hu,_,_⟩ := original_split_partition_on_group split.family.componentSource split.family.jdEmbedding
  change originalSeries split.family.jdEmbedding (pairedSeries split.family.componentSource) ∪
    originalSeries split.family.jdEmbedding (singleSeries split.family.componentSource) = split.series at hu
  have h60 : Nat.card (split.series ∪ twisted.series : Set (Irr N)) = 60 :=
    (original_census60 zN split.signSource twisted.signSource hsplitT v mT hmT hcardT htwistedT).2.2.2.1
  refine ⟨h60,?_⟩
  intro chi hchi
  have hstab : CyclicAutomorphismAmbient.characterStabilizer chi =
      chi.realization.automorphismStabilizer := by
    ext a
    change (∀ n, chi (a n) = chi n) ↔
      (∀ n, chi.realization.character (a n) = chi.realization.character n)
    rw [chi.realization_character]
  rcases hchi with hs | ht
  · rw [←hu] at hs
    rcases hs with hp | hr
    · obtain ⟨X,Q,hQ,_⟩ := (original_split_paired20 split.family).2 chi hp
      have he : ∃ R : CyclotomicMatchedPairRealization N chi.realization
          (CyclicAutomorphismAmbient.characterStabilizer chi),
          R.pair.alpha.field = cyclotomicField (torusOrder p * p) :=
        ⟨Q,by simpa only [hsplitPrime] using hQ⟩
      exact (congrArg (fun A : Subgroup (MulAut N) =>
        ∃ R : CyclotomicMatchedPairRealization N chi.realization A,
          R.pair.alpha.field = cyclotomicField (torusOrder p * p)) hstab).mp he
    · rw [heq] at hr
      obtain ⟨i,hi⟩ := hr
      obtain ⟨Q,hQ⟩ := hmatched i
      exact same_character_matched _ chi hi _ Q hQ
  · obtain ⟨X,Q,hQ,_⟩ := (original_twisted_paired20 twisted.family).2 chi ht
    have he : ∃ R : CyclotomicMatchedPairRealization N chi.realization
        (CyclicAutomorphismAmbient.characterStabilizer chi),
        R.pair.alpha.field = cyclotomicField (torusOrder p * p) :=
      ⟨Q,by simpa only [htwistedPrime] using hQ⟩
    exact (congrArg (fun A : Subgroup (MulAut N) =>
      ∃ R : CyclotomicMatchedPairRealization N chi.realization A,
        R.pair.alpha.field = cyclotomicField (torusOrder p * p)) hstab).mp he

end Feit.E7OrderFourOriginalAllSixtyR46
