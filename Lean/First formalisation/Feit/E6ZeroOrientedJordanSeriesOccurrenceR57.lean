import Feit.E6ZeroOrientedJordanInputsR57
import Feit.E6ZeroOrientedRawOriginalMatchedR57

/-! Original even-period split pairs with CE occurrence derived from the
SAME canonical Jordan character. The actual dual-isotypy image, admissible
semisimple fixed parameter and connected rational-centralizer condition feed
the universal SFTV2025 Lemma4.9 series preimage. Literal inflation through the
SAME surjective jPi identifies that preimage with the already selected rho.
The actual normal-equivalence series dictionary then gives the consumed hocc.
Canonical membership is CS2013 Theorem2.7 on the actual connected-centre
family. CE model/block dictionaries and all geometry/cover data remain explicit.
The original application specializes d=3; no arbitrary dual labels are equated. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedJordanSeriesOccurrenceR57
open scoped MatrixGroups
open NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicSemidirectDetectorGeometry E7RationalSeriesBasicSetR44
open E6ZeroNeutralParameterOrderR56 IntegralFunctionBasis ResidueBrauerCharacter OrdinaryCharacterAction
open E7DiagonalPairOriginalUpperR44 (embedded embedded_field)
open E6ZeroOrientedCanonicalPhaseR57 (cubic_base_bound)

open E6ZeroCyclicLabelsR53
open E6ZeroOrientedJordanInputsR57 (Gamma)

variable {JU : Type*} [Group JU] [Finite JU]
  (jUnipotent : Triple 3 → Irr JU) (jInjective : Function.Injective jUnipotent)
  (jRational : ∀ i, (jUnipotent i).field ≤ ⊥)
  (jBrauerU : BrauerRealisationInput JU)
  (jCoefficientLabel : Gamma → Triple 3 → Triple 3)
  (jLabel : ∀ sigma i, Irr.galoisConjugate jBrauerU sigma (jUnipotent i) =
    jUnipotent (jCoefficientLabel sigma i))


variable {JGtilde JGdual : Type*} [Group JGtilde] [Finite JGtilde] [Group JGdual]
  (jParameter : JGdual) (jOrder : orderOf jParameter = 3)
  (jCommon : Monoid.exponent JGdual = Monoid.exponent JGtilde)
  (jordan : JGdual → Triple 3 → Irr JGtilde) (jBrauerT : BrauerRealisationInput JGtilde)
  (jExponent : Gamma → ℕ)
  (jCoprime : ∀ sigma, Nat.Coprime (jExponent sigma) (Monoid.exponent JGtilde))
  (jRoot : ∀ sigma (z : cyclotomicClosure), z ^ Monoid.exponent JGtilde = 1 →
    sigma z = z ^ jExponent sigma)
  (jSV : ∀ sigma r, Nat.Coprime r (Monoid.exponent JGtilde) →
    (∀ z : cyclotomicClosure, z ^ Monoid.exponent JGtilde = 1 → sigma z = z ^ r) →
    ∀ i, Irr.galoisConjugate jBrauerT sigma (jordan jParameter i) = jordan (jParameter ^ r) (jCoefficientLabel sigma i))
  (jZeta : cyclotomicClosure) (jPrimitive : IsPrimitiveRoot jZeta 3)


variable (jDualTorus : Subgroup JGdual) (jInTorus : jParameter ∈ jDualTorus)
  (jConjugationLabel : JGdual → JGdual → Triple 3 → Triple 3)
  (jConjugation : ∀ t w, jParameter ∈ jDualTorus → w ∈ Subgroup.normalizer (jDualTorus : Set JGdual) →
    w * jParameter * w⁻¹ = t → ∀ i,
    jordan t (jConjugationLabel t w i) = jordan jParameter i)
  (jInverter : JGdual) (jNormalizer : jInverter ∈ Subgroup.normalizer (jDualTorus : Set JGdual))
  (jInverse : jInverter * jParameter * jInverter⁻¹ = jParameter⁻¹)
  (jFlip : ∀ i, jConjugationLabel jParameter⁻¹ jInverter i = flip i)


variable (jPhiT jGammaT : MulAut JGtilde) (p0 : ℕ)
  (jField : ∀ i g, jordan jParameter i g = jordan (jParameter ^ p0) i (jPhiT.symm g))
  (jGraph : ∀ i g, jordan jParameter i g = jordan jParameter (flip i) (jGammaT.symm g))


variable {N : Type} [Group N] [Fintype N]
  (jPi : JGtilde →* N) (jSurjective : Function.Surjective jPi)
  (jRho : Triple 3 → OrdinaryIrreducibleCharacter N)
  (jInflate : ∀ i t, jordan jParameter i t = (jRho i).character (jPi t))
  (phiN gammaN : MulAut N)
  (jPhiN : ∀ t, jPi (jPhiT t) = phiN (jPi t))
  (jGammaN : ∀ t, jPi (jGammaT t) = gammaN (jPi t))



include jInjective jRational jLabel jOrder jCommon jCoprime jRoot jSV jPrimitive
  jInTorus jConjugation jNormalizer jInverse jFlip jField jGraph jSurjective jInflate jPhiN jGammaN in
theorem odd_split_from_original_jordan_series
    (label0 : Triple 3) (horiented : label0 = (0,1,2) ∨ label0 = (0,2,1))
    (e0 : MulAut N)
    (hgenerator : (p0 % 3 = 1 ∧ e0 = phiN) ∨
      (p0 % 3 = 2 ∧ e0 = gammaN * phiN))
    (a m : ℕ) (ha : 0 < a) (hm : Odd m) (horder : orderOf e0 = 2 ^ a * m)
    (hbeta : Commute gammaN (e0 ^ (2 ^ a)))
    (hA : BrauerRealisationInput (Ambient e0))
    (hNormal : BrauerRealisationInput (normal e0))
    (hMiddle : BrauerRealisationInput (B3OddMiddleDualityR44.middle e0 (2 ^ a)))
    {G U Label : Type} [Group G] [Group U]
    (series : Label → Set (Irr (normal e0))) (label : Label)
    (classOf : G → Label) (parameter : Label → G) (s : G)
    (hlabel : classOf s = label) (hparameter : parameter label = s)
    (d : ℕ) [NeZero d] (hparameterOrder : orderOf s = d)
    (hparameterDiv : d ∣ Monoid.exponent (normal e0))
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta d)
    (hSFT : ∀ gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∀ chi ∈ series label, ∃ k : ℕ, gamma zeta = zeta ^ k ∧
        Irr.galoisConjugate hNormal gamma chi ∈ series (classOf (s ^ k)))
    (hpartition : ∀ s t (chi : Irr (normal e0)), chi ∈ series s → chi ∈ series t → s = t)
    (perm : Ambient e0 → Label → Label)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    [NeZero p0] (hkappa : 0 < p0)
    (hk : Odd p0) (hcop : Nat.Coprime 24 p0)
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ 3 * p0 →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal e0))
    (Fdual : G →* G) (semisimple : G → Prop) (Good : ℕ → Prop)
    (hgoodE6 : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ell ≠ 3 → Good ell)
    (evaluate : (Fin 6 → ℤ) → U →* G) (zeta3 : U) (h3 : zeta3 ^ 3 = 1)
    (b z : G) (hz : z ∈ Subgroup.center G) (hz3 : z ^ 3 = 1)
    (hs : s = (MulAut.conj b) (neutralLift evaluate zeta3 1 0) * z)
    (hsemisimple : semisimple s) (hfixed_1 : Fdual s = s)
    (jDualMap : G →* JGdual) (jDualParameter : jDualMap s = jParameter)
    (jUpSeries : JGdual → Set (Irr JGtilde)) (jDownSeries : G → Set (Irr N))
    (jCanonicalSeries : ∀ t, jordan jParameter t ∈ jUpSeries jParameter)
    (jConnected : JGdual → Prop) (jConnectedAt : jConnected jParameter)
    (jSeriesIsotypy : ∀ t : G, semisimple t → Fdual t = t →
      jConnected (jDualMap t) → ∀ theta ∈ jUpSeries (jDualMap t),
        ∃ psi ∈ jDownSeries t, ∀ x, theta x = psi (jPi x))
    (jNormalDictionary : ∀ t (r : OrdinaryIrreducibleCharacter N),
      Irr.ofOrdinary r ∈ jDownSeries t → embedded e0 r ∈ series (classOf t))
    (componentOrder : ℕ)
    (hcomponent : componentOrder ∣ 3)
    (hmodels : ∀ psi : Irr (normal e0), ∃ n : ℕ,
      ∃ R : Representation Fbasis (normal e0) (Fin n → Fbasis),
        ∀ x, (R.character x : ℂ) = psi x)
    (CEblocks : ∀ (ell : ℕ) (hell : ell.Prime),
      Label → Set (ModularBlocks.Block (residue ell hell).field (normal e0)))
    (hblocks : ∀ (ell : ℕ) (hell : ell.Prime) (t : Label),
      CEblocks ell hell t = E6ZeroRationalUpperR54.seriesBlocks
        (residue ell hell) Fbasis (series t))
    (hCEpublished :
      (∀ psi : Irr (normal e0), ∃ n : ℕ,
        ∃ R : Representation Fbasis (normal e0) (Fin n → Fbasis),
          ∀ x, (R.character x : ℂ) = psi x) →
      ∀ t : Label, semisimple (parameter t) → Fdual (parameter t) = parameter t →
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ p0 →
      Nat.Coprime ell componentOrder → Nat.Coprime ell (orderOf (parameter t)) →
      letI : Fact ell.Prime := ⟨hell⟩
      IsBasisOfLattice
        (fun i : Selected (series t) =>
          fun n : PrimeRegularElement (G := normal e0) ell => selectedCharacter i n.val)
        (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
          ((residue ell hell).primeRegularRootLift (normal e0))
          (CEblocks ell hell t) => psi.val.val))
    {Z : Type} [Group Z] (E : Z →* Z) (i : N →* Z) (hi : Function.Injective i)
    (hcompat : ∀ n, i (e0 n) = E (i n))
    (hfixed : ∀ x, E^[2 ^ a * m] x = x → ∃ n, i n = x)
    (B : Subgroup Z)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * E^[2 ^ a * m] b = c)
    {K L : Type} [Field K] [Field L] [Finite K] [CharP L p0]
    (hp : p0.Prime) (hp5 : 5 ≤ p0) (hK : Nat.card K = p0 ^ 2)
    (j0 : SL(2, K) × SL(2, L) →* N)
    (hker : ∀ y, j0 y = 1 ↔ y = 1 ∨
      (y.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (y.2 : Matrix (Fin 2) (Fin 2) L) = -1)
    (hjB : ∀ y, i (j0 y) ∈ B)
    (hEj : ∀ y, E (i (j0 y)) = i (j0 y))
    (hEB : ∀ z ∈ B, E z ∈ B) (Delta : Subgroup N)
    (hcentral : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    (hdiagonal : ∀ d ∈ Delta, e0 d = d ^ p0 ∨ e0 d = (d ^ p0)⁻¹)
    [IsMulCommutative Delta]
    {Up T C Q : Type} [Group Up] [Group T] [Finite T] [Group C]
    [Group Q] [Finite Q] [Group.IsPerfect Q]
    (Eup : Up →* Up) (central : Up →* Z)
    (hcentralE : ∀ u, central (Eup u) = E (central u))
    (Bup Tup : Subgroup Up) (hBimage : Bup.map central = B)
    (hEupB : ∀ u ∈ Bup, Eup u ∈ Bup)
    (hcentralKernel : ∀ u, central u = 1 → u ∈ Tup)
    (hcentralCube : ∀ u, central u = 1 → u ^ 3 = 1)
    (hBtwo : ∀ u, u ∈ Bup → u ∈ Tup → ∃ n : ℕ, u ^ (2 ^ n) = 1)
    (S : Subgroup N)
    [(E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers e0).subtype S).Normal]
    (hSfixed : S = (((E6ZeroSameBSimpleLiftR55.splitFixed Eup (2 ^ a * m)).map central).comap i))
    (boundary : N →* C) (torus : T →* N) (connecting : T →* C)
    (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (P : Sylow 3 T) (hSkernel : S = boundary.ker)
    (hDeltaModel : Delta = (P : Subgroup T).map torus)
    (hnoncomm : ¬ IsMulCommutative
      (E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers e0).subtype S))
    (chi : Irr S) (hrestrict : ∀ s : S, (jRho label0).character (s : N) = chi s)
    (hchiField : chi.field = cyclotomicField 3)
    (jAut : Ambient e0 →* MulAut S) (hjAut : Function.Injective jAut)
    (hconj : ∀ b s, SemidirectProduct.inl ((jAut b s : S) : N) =
      b * SemidirectProduct.inl (s : N) * b⁻¹)
    (gamma : MulAut S) (hgammaS : ∀ x : S, (gamma x : N) = gammaN (x : N))
    (hform : ∀ t : MulAut S, ∃ b : Ambient e0, t = jAut b ∨ t = jAut b * gamma)
    (piQ : Q →* S) (hpiQ : Function.Surjective piQ)
    (hkerQ : piQ.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ q, chiQ.character q = chi (piQ q))
    (lift : Ambient e0 →* MulAut Q) (hlift : ∀ b q, piQ (lift b q) = jAut b (piQ q))
    (hSub : ∀ H : Subgroup (Ambient e0), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ pair : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      pair.pair.alpha.field = cyclotomicField (24 * p0) ∧ pair.pair.alpha.degree = 1 := by
  have hConnected : jConnected (jDualMap s) := by
    rw [jDualParameter]
    exact jConnectedAt
  have hCanonical : jordan jParameter label0 ∈ jUpSeries (jDualMap s) := by
    rw [jDualParameter]
    exact jCanonicalSeries label0
  obtain ⟨psi, hpsi, hPullback⟩ :=
    jSeriesIsotypy s hsemisimple hfixed_1 hConnected
      (jordan jParameter label0) hCanonical
  have hSame : psi = Irr.ofOrdinary (jRho label0) := by
    apply Irr.ext
    intro n
    obtain ⟨x, rfl⟩ := jSurjective n
    exact (hPullback x).symm.trans (jInflate label0 x)
  have hDown : Irr.ofOrdinary (jRho label0) ∈ jDownSeries s := hSame ▸ hpsi
  have hocc : embedded e0 (jRho label0) ∈ series label := by
    rw [← hlabel]
    exact jNormalDictionary s (jRho label0) hDown
  obtain ⟨hfield, hdualN, hphi, hother⟩ :=
    E6ZeroOrientedJordanInputsR57.original_rho_inputs
      jUnipotent jInjective jRational jBrauerU jCoefficientLabel jLabel
      jParameter jOrder jCommon jordan jBrauerT jExponent jCoprime jRoot jSV jZeta jPrimitive
      jDualTorus jInTorus jConjugationLabel jConjugation jInverter jNormalizer jInverse jFlip
      jPhiT jGammaT p0 jField jGraph jPi jSurjective jRho jInflate
      phiN gammaN jPhiN jGammaN S.subtype (chi : S → ℂ)
      label0 horiented hrestrict hchiField
  have hinvariant : ∀ n, (jRho label0).character (e0 n) =
      (jRho label0).character n := by
    rcases hgenerator with ⟨hp1,hE⟩ | ⟨hp2,hE⟩
    · rw [hE]; exact hphi hp1
    · rw [hE]; exact (hother hp2).1
  have hdualS : ∀ x : S, chi (gamma x) = star (chi x) := by
    intro x
    rw [← hrestrict (gamma x), hgammaS, hdualN, hrestrict x]
  exact E6ZeroOrientedRawOriginalMatchedR57.odd_split_from_original_neutral_series
    e0 (jRho label0) a m hm horder hfield hinvariant gammaN
    hbeta hdualN hA hNormal hMiddle series label classOf parameter
    s hlabel hparameter d hparameterOrder hparameterDiv zeta hzeta hocc
    hSFT hpartition perm hperm Fbasis p0 hkappa hk hcop
    residue hpublished Fdual semisimple Good hgoodE6 evaluate zeta3 h3
    b z hz hz3 hs hsemisimple hfixed_1 componentOrder hcomponent
    hmodels CEblocks hblocks hCEpublished E i hi hcompat hfixed
    B hLangB hp hp5 hK j0 hker hjB hEj
    hEB Delta hcentral hinter hdiagonal Eup central hcentralE Bup
    Tup hBimage hEupB hcentralKernel hcentralCube hBtwo S hSfixed boundary
    torus connecting hnaturality honto hcard P hSkernel hDeltaModel hnoncomm
    chi hrestrict hchiField jAut hjAut hconj gamma hdualS hform
    piQ hpiQ hkerQ chiQ hinflate lift hlift hSub hBB
    hBU

include jInjective jRational jLabel jOrder jCommon jCoprime jRoot jSV jPrimitive
  jInTorus jConjugation jNormalizer jInverse jFlip jField jGraph jSurjective jInflate jPhiN jGammaN in
theorem two_split_from_original_jordan_series
    (label0 : Triple 3) (horiented : label0 = (0,1,2) ∨ label0 = (0,2,1))
    (e0 : MulAut N)
    (hchar2 : p0 = 2) (hgenerator : e0 = gammaN * phiN)
    (a m : ℕ) (ha : 0 < a) (hm : Odd m) (horder : orderOf e0 = 2 ^ a * m)
    (hbeta : Commute gammaN (e0 ^ (2 ^ a)))
    (hA : BrauerRealisationInput (Ambient e0))
    (hNormal : BrauerRealisationInput (normal e0))
    (hMiddle : BrauerRealisationInput (B3OddMiddleDualityR44.middle e0 (2 ^ a)))
    {G U Label : Type} [Group G] [Group U]
    (series : Label → Set (Irr (normal e0))) (label : Label)
    (classOf : G → Label) (parameter : Label → G) (s : G)
    (hlabel : classOf s = label) (hparameter : parameter label = s)
    (d : ℕ) [NeZero d] (hparameterOrder : orderOf s = d)
    (hparameterDiv : d ∣ Monoid.exponent (normal e0))
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta d)
    (hSFT : ∀ gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∀ chi ∈ series label, ∃ k : ℕ, gamma zeta = zeta ^ k ∧
        Irr.galoisConjugate hNormal gamma chi ∈ series (classOf (s ^ k)))
    (hpartition : ∀ s t (chi : Irr (normal e0)), chi ∈ series s → chi ∈ series t → s = t)
    (perm : Ambient e0 → Label → Label)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ 3 * 1 →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal e0))
    (Fdual : G →* G) (semisimple : G → Prop) (Good : ℕ → Prop)
    (hgoodE6 : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ell ≠ 3 → Good ell)
    (evaluate : (Fin 6 → ℤ) → U →* G) (zeta3 : U) (h3 : zeta3 ^ 3 = 1)
    (b z : G) (hz : z ∈ Subgroup.center G) (hz3 : z ^ 3 = 1)
    (hs : s = (MulAut.conj b) (neutralLift evaluate zeta3 1 0) * z)
    (hsemisimple : semisimple s) (hfixed_1 : Fdual s = s)
    (jDualMap : G →* JGdual) (jDualParameter : jDualMap s = jParameter)
    (jUpSeries : JGdual → Set (Irr JGtilde)) (jDownSeries : G → Set (Irr N))
    (jCanonicalSeries : ∀ t, jordan jParameter t ∈ jUpSeries jParameter)
    (jConnected : JGdual → Prop) (jConnectedAt : jConnected jParameter)
    (jSeriesIsotypy : ∀ t : G, semisimple t → Fdual t = t →
      jConnected (jDualMap t) → ∀ theta ∈ jUpSeries (jDualMap t),
        ∃ psi ∈ jDownSeries t, ∀ x, theta x = psi (jPi x))
    (jNormalDictionary : ∀ t (r : OrdinaryIrreducibleCharacter N),
      Irr.ofOrdinary r ∈ jDownSeries t → embedded e0 r ∈ series (classOf t))
    (componentOrder : ℕ)
    (hcomponent : componentOrder ∣ 3)
    (hmodels : ∀ psi : Irr (normal e0), ∃ n : ℕ,
      ∃ R : Representation Fbasis (normal e0) (Fin n → Fbasis),
        ∀ x, (R.character x : ℂ) = psi x)
    (CEblocks : ∀ (ell : ℕ) (hell : ell.Prime),
      Label → Set (ModularBlocks.Block (residue ell hell).field (normal e0)))
    (hblocks : ∀ (ell : ℕ) (hell : ell.Prime) (t : Label),
      CEblocks ell hell t = E6ZeroRationalUpperR54.seriesBlocks
        (residue ell hell) Fbasis (series t))
    (hCEpublished :
      (∀ psi : Irr (normal e0), ∃ n : ℕ,
        ∃ R : Representation Fbasis (normal e0) (Fin n → Fbasis),
          ∀ x, (R.character x : ℂ) = psi x) →
      ∀ t : Label, semisimple (parameter t) → Fdual (parameter t) = parameter t →
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ 2 →
      Nat.Coprime ell componentOrder → Nat.Coprime ell (orderOf (parameter t)) →
      letI : Fact ell.Prime := ⟨hell⟩
      IsBasisOfLattice
        (fun i : Selected (series t) =>
          fun n : PrimeRegularElement (G := normal e0) ell => selectedCharacter i n.val)
        (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
          ((residue ell hell).primeRegularRootLift (normal e0))
          (CEblocks ell hell t) => psi.val.val))
    {Z : Type} [Group Z] (E : Z →* Z) (i : N →* Z) (hi : Function.Injective i)
    (hcompat : ∀ n, i (e0 n) = E (i n))
    (hfixed : ∀ x, E^[2 ^ a * m] x = x → ∃ n, i n = x)
    (B : Subgroup Z)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * E^[2 ^ a * m] b = c)
    (u t : N) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hut : Commute u t) (huB : i u ∈ B) (htB : i t ∈ B)
    (hEu : E (i u) = i u) (hEt : E (i t) = i t)
    (hEB : ∀ z ∈ B, E z ∈ B) (Delta : Subgroup N)
    (hcentral : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    (hdiagonal : ∀ d ∈ Delta, e0 d = d ^ 2 ∨ e0 d = (d ^ 2)⁻¹)
    [IsMulCommutative Delta]
    {Up T C Q : Type} [Group Up] [Group T] [Finite T] [Group C]
    [Group Q] [Finite Q] [Group.IsPerfect Q]
    (Eup : Up →* Up) (central : Up →* Z)
    (hcentralE : ∀ u, central (Eup u) = E (central u))
    (Bup Tup : Subgroup Up) (hBimage : Bup.map central = B)
    (hEupB : ∀ u ∈ Bup, Eup u ∈ Bup)
    (hcentralKernel : ∀ u, central u = 1 → u ∈ Tup)
    (hcentralCube : ∀ u, central u = 1 → u ^ 3 = 1)
    (hBtwo : ∀ u, u ∈ Bup → u ∈ Tup → ∃ n : ℕ, u ^ (2 ^ n) = 1)
    (S : Subgroup N)
    [(E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers e0).subtype S).Normal]
    (hSfixed : S = (((E6ZeroSameBSimpleLiftR55.splitFixed Eup (2 ^ a * m)).map central).comap i))
    (boundary : N →* C) (torus : T →* N) (connecting : T →* C)
    (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (P : Sylow 3 T) (hSkernel : S = boundary.ker)
    (hDeltaModel : Delta = (P : Subgroup T).map torus)
    (hnoncomm : ¬ IsMulCommutative
      (E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers e0).subtype S))
    (chi : Irr S) (hrestrict : ∀ s : S, (jRho label0).character (s : N) = chi s)
    (hchiField : chi.field = cyclotomicField 3)
    (jAut : Ambient e0 →* MulAut S) (hjAut : Function.Injective jAut)
    (hconj : ∀ b s, SemidirectProduct.inl ((jAut b s : S) : N) =
      b * SemidirectProduct.inl (s : N) * b⁻¹)
    (gamma : MulAut S) (hgammaS : ∀ x : S, (gamma x : N) = gammaN (x : N))
    (hform : ∀ t : MulAut S, ∃ b : Ambient e0, t = jAut b ∨ t = jAut b * gamma)
    (piQ : Q →* S) (hpiQ : Function.Surjective piQ)
    (hkerQ : piQ.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ q, chiQ.character q = chi (piQ q))
    (lift : Ambient e0 →* MulAut Q) (hlift : ∀ b q, piQ (lift b q) = jAut b (piQ q))
    (hSub : ∀ H : Subgroup (Ambient e0), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ pair : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      pair.pair.alpha.field = cyclotomicField (24 * 1) ∧ pair.pair.alpha.degree = 1 := by
  have hConnected : jConnected (jDualMap s) := by
    rw [jDualParameter]
    exact jConnectedAt
  have hCanonical : jordan jParameter label0 ∈ jUpSeries (jDualMap s) := by
    rw [jDualParameter]
    exact jCanonicalSeries label0
  obtain ⟨psi, hpsi, hPullback⟩ :=
    jSeriesIsotypy s hsemisimple hfixed_1 hConnected
      (jordan jParameter label0) hCanonical
  have hSame : psi = Irr.ofOrdinary (jRho label0) := by
    apply Irr.ext
    intro n
    obtain ⟨x, rfl⟩ := jSurjective n
    exact (hPullback x).symm.trans (jInflate label0 x)
  have hDown : Irr.ofOrdinary (jRho label0) ∈ jDownSeries s := hSame ▸ hpsi
  have hocc : embedded e0 (jRho label0) ∈ series label := by
    rw [← hlabel]
    exact jNormalDictionary s (jRho label0) hDown
  obtain ⟨hfield, hdualN, hphi, hother⟩ :=
    E6ZeroOrientedJordanInputsR57.original_rho_inputs
      jUnipotent jInjective jRational jBrauerU jCoefficientLabel jLabel
      jParameter jOrder jCommon jordan jBrauerT jExponent jCoprime jRoot jSV jZeta jPrimitive
      jDualTorus jInTorus jConjugationLabel jConjugation jInverter jNormalizer jInverse jFlip
      jPhiT jGammaT p0 jField jGraph jPi jSurjective jRho jInflate
      phiN gammaN jPhiN jGammaN S.subtype (chi : S → ℂ)
      label0 horiented hrestrict hchiField
  have hinvariant : ∀ n, (jRho label0).character (e0 n) =
      (jRho label0).character n := by
    have hp2 : p0 % 3 = 2 := by rw [hchar2]
    rw [hgenerator]
    exact (hother hp2).1
  have hdualS : ∀ x : S, chi (gamma x) = star (chi x) := by
    intro x
    rw [← hrestrict (gamma x), hgammaS, hdualN, hrestrict x]
  exact E6ZeroOrientedRawOriginalMatchedR57.two_split_from_original_neutral_series
    e0 (jRho label0) a m hm horder hfield hinvariant gammaN
    hbeta hdualN hA hNormal hMiddle series label classOf parameter
    s hlabel hparameter d hparameterOrder hparameterDiv zeta hzeta hocc
    hSFT hpartition perm hperm Fbasis residue hpublished Fdual semisimple
    Good hgoodE6 evaluate zeta3 h3 b z hz hz3
    hs hsemisimple hfixed_1 componentOrder hcomponent hmodels CEblocks hblocks hCEpublished
    E i hi hcompat hfixed B hLangB u t
    hu ht hut huB htB hEu hEt hEB Delta
    hcentral hinter hdiagonal Eup central hcentralE Bup Tup hBimage
    hEupB hcentralKernel hcentralCube hBtwo S hSfixed boundary torus connecting
    hnaturality honto hcard P hSkernel hDeltaModel hnoncomm chi hrestrict
    hchiField jAut hjAut hconj gamma hdualS hform piQ hpiQ
    hkerQ chiQ hinflate lift hlift hSub hBB hBU

end Feit.E6ZeroOrientedJordanSeriesOccurrenceR57
