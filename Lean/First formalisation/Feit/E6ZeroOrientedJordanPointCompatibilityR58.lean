import Feit.E6ZeroOrientedJordanGeometricPeriodR58

/-! Original even-split E6 pairs with the SAME point-action compatibility derived.
The existing connected-centre Lang application supplies finite jPi surjectivity.
Its literal fixed quotient gives jIncl(jPi t)=jq(jUpFixed t). The actual positive
field and graph maps on the SAME regular embedding, their four geometric and
fixed-point interpretation squares, and the retained finite action squares then
give compatibility at every adjoint finite point and for the original generator.
Those four interpretation squares are structural applicability, not consequences
of source33 character covariance or GM regular-embedding definitions alone.
One GeometricPeriod call retains the SAME rho/chi/X/j/B/Lang/line/Y and nonpure
return in each branch. The simple-character field dictionary remains explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedJordanPointCompatibilityR58
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open scoped MatrixGroups
open NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicSemidirectDetectorGeometry E7RationalSeriesBasicSetR44
open E6ZeroNeutralParameterOrderR56 IntegralFunctionBasis ResidueBrauerCharacter OrdinaryCharacterAction
open E7DiagonalPairOriginalUpperR44 (embedded embedded_field)
open E6ZeroOrientedCanonicalPhaseR57 (cubic_base_bound)

open E6ZeroCyclicLabelsR53
open E6ZeroOrientedJordanInputsR57 (Gamma)

open E6ZeroOrientedJordanConnectedCentralizerR58 (rationalCentralizerCondition)

variable {JU : Type*} [Group JU] [Finite JU]
  (jUnipotent : Triple 3 → Irr JU) (jInjective : Function.Injective jUnipotent)
  (jRational : ∀ i, (jUnipotent i).field ≤ ⊥)
  (jBrauerU : BrauerRealisationInput JU)
  (jCoefficientLabel : Gamma → Triple 3 → Triple 3)
  (jLabel : ∀ sigma i, Irr.galoisConjugate jBrauerU sigma (jUnipotent i) =
    jUnipotent (jCoefficientLabel sigma i))


variable {JGtilde : Type} {JGdual : Type*} [Group JGtilde] [Finite JGtilde] [Group JGdual]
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
  (jPi : JGtilde →* N)
  (jRho : Triple 3 → OrdinaryIrreducibleCharacter N)
  (jInflate : ∀ i t, jordan jParameter i t = (jRho i).character (jPi t))
  (phiN gammaN : MulAut N)
  (jPhiN : ∀ t, jPi (jPhiT t) = phiN (jPi t))
  (jGammaN : ∀ t, jPi (jGammaT t) = gammaN (jPi t))



variable (ZFbase ZK : Type) [Field ZFbase] [Fintype ZFbase]
  [Field ZK] [Algebra ZFbase ZK] [IsAlgClosed ZK]
  {JGeom JDGeom : Type} [Group JGeom] [Group JDGeom]
  (jq : JGeom →* JDGeom) (jF : JGeom →* JGeom) (jFD : JDGeom →* JDGeom)
  (jqF : ∀ x, jq (jF x) = jFD (jq x))
  (jUpFixed : JGtilde ≃* E8RealOddOriginalFixedQuotientR50.fixed jF)
  (jDownFixed : E8RealOddOriginalFixedQuotientR50.fixed jFD ≃* N)
  (jPiIdentity : jPi = E7A1D6OriginalAdjointProjectionR56.originalProjection
    jq jF jFD jqF jUpFixed jDownFixed)
  (jZ : Grp (Over (Spec (CommRingCat.of ZK)))) (jFZ : End jZ)
  (jCenterPoints : (AlgebraicSchemeActionR8.base ZK ⟶ jZ.X) ≃* jq.ker)
  (jCenterForward : ∀ z,
    (jCenterPoints (GroupSchemeFixedPointActionR8.pointEnd ZK jFZ z) : JGeom) =
      jF (jCenterPoints z))
  (jLang : FiniteModelSteinbergGeneralR11.LangStatement)
  (jCenterDomain : FiniteModelSteinbergR11.Domain ZFbase ZK jZ jFZ)
  (jqSurjective : Function.Surjective jq)

variable {JDualGeom JSC Fundamental : Type*}
  [Group JDualGeom] [Group JSC] [Group Fundamental]
  (jDualF : JDualGeom →* JDualGeom)
  (jDualFixed : JGdual ≃* E8RealOddOriginalFixedQuotientR50.fixed jDualF)
  (jIdentity : (t : JDualGeom) →
    Subgroup (Subgroup.centralizer ({t} : Set JDualGeom)))
  [jIdentityNormal : ∀ t, (jIdentity t).Normal]
  (jCover : JSC →* JDualGeom) (jKernel : jCover.ker ≃* Fundamental)
  (jCenterCriterion : ConnectedSpace jZ.X.left → Subsingleton Fundamental)
  (jSemisimple : JDualGeom → Prop)
  (jComponentEmbedding : ∀ t, jSemisimple t →
    ∃ e : (Subgroup.centralizer ({t} : Set JDualGeom) ⧸ jIdentity t) →* jCover.ker,
      Function.Injective e)



local notation "jIncl" =>
  (MonoidHom.comp (Subgroup.subtype (E8RealOddOriginalFixedQuotientR50.fixed jFD))
    (MulEquiv.toMonoidHom (MulEquiv.symm jDownFixed)))

include jInjective jRational jLabel jOrder jCommon jCoprime jRoot jSV jPrimitive
  jInTorus jConjugation jNormalizer jInverse jFlip jField jGraph jInflate jPhiN jGammaN
  jPiIdentity jCenterForward jLang jCenterDomain jqSurjective
  jCenterCriterion jComponentEmbedding jKernel in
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
    (jSemisimpleMap : ∀ t : G, semisimple t →
      jSemisimple (jDualFixed (jDualMap t)).val)
    (jSeriesIsotypy : ∀ t : G, semisimple t → Fdual t = t →
      rationalCentralizerCondition jDualF jIdentity (jDualFixed (jDualMap t)).val →
      ∀ theta ∈ jUpSeries (jDualMap t),
        ∃ psi ∈ jDownSeries t, ∀ x, theta x = psi (jPi x))
    (jNormalDictionary : ∀ t (r : OrdinaryIrreducibleCharacter N),
      Irr.ofOrdinary r ∈ jDownSeries t → embedded e0 r ∈ series (classOf t))
    (componentOrder : ℕ)
    (hcomponent : componentOrder ∣ 3)
    (CEblocks : ∀ (ell : ℕ) (hell : ell.Prime),
      Label → Set (ModularBlocks.Block (residue ell hell).field (normal e0)))
    (hblocks : ∀ (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis],
      (∀ psi : Irr (normal e0), ∃ n : ℕ,
        ∃ R : Representation Fbasis (normal e0) (Fin n → Fbasis),
          ∀ x, (R.character x : ℂ) = psi x) →
      ∀ (ell : ℕ) (hell : ell.Prime) (t : Label),
        CEblocks ell hell t = E6ZeroRationalUpperR54.seriesBlocks
          (residue ell hell) Fbasis (series t))
    (hCEpublished : ∀ (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis],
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
    (E : JDGeom →* JDGeom)
    (phiD : JDGeom →* JDGeom) (gammaD : MulAut JDGeom)
    (hFsplit : ∀ x : JDGeom, phiD^[2 ^ a * m] x = jFD x)
    (hGraphTwo : Function.Involutive (gammaD : JDGeom → JDGeom))
    (hGraphField : Function.Commute (gammaD : JDGeom → JDGeom)
      (phiD : JDGeom → JDGeom))
    (hEchoice : (p0 % 3 = 1 ∧ E = phiD) ∨
      (p0 % 3 = 2 ∧ E = gammaD.toMonoidHom.comp phiD))
    (phiUp : JGeom →* JGeom) (gammaUp : MulAut JGeom)
    (hUpPhi : ∀ t : JGtilde, (jUpFixed (jPhiT t) : JGeom) = phiUp (jUpFixed t))
    (hUpGamma : ∀ t : JGtilde, (jUpFixed (jGammaT t) : JGeom) = gammaUp (jUpFixed t))
    (hqPhi : ∀ x : JGeom, jq (phiUp x) = phiD (jq x))
    (hqGamma : ∀ x : JGeom, jq (gammaUp x) = gammaD (jq x))
    (B : Subgroup JDGeom)
    (BFbase : Type) [Field BFbase] [Fintype BFbase] [Algebra BFbase ZK]
    (Bmodel : Grp (Over (Spec (CommRingCat.of ZK)))) (Bfrobenius : End Bmodel)
    (Bpoints : (AlgebraicSchemeActionR8.base ZK ⟶ Bmodel.X) ≃* B)
    (Bforward : ∀ x,
      (Bpoints (GroupSchemeFixedPointActionR8.pointEnd ZK Bfrobenius x) : JDGeom) =
        E^[2 ^ a * m] (Bpoints x))
    (BDomain : FiniteModelSteinbergR11.Domain BFbase ZK Bmodel Bfrobenius)
    {K L : Type} [Field K] [Field L] [Finite K] [CharP L p0]
    (hp : p0.Prime) (hp5 : 5 ≤ p0) (hK : Nat.card K = p0 ^ 2)
    (j0 : SL(2, K) × SL(2, L) →* N)
    (hker : ∀ y, j0 y = 1 ↔ y = 1 ∨
      (y.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (y.2 : Matrix (Fin 2) (Fin 2) L) = -1)
    (hjB : ∀ y, jIncl (j0 y) ∈ B)
    (hEj : ∀ y, E (jIncl (j0 y)) = jIncl (j0 y))
    (hEB : ∀ z ∈ B, E z ∈ B) (Delta : Subgroup N)
    (hcentral : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (jIncl d))
    (hinter : B ⊓ Delta.map jIncl = ⊥)
    (hdiagonal : ∀ d ∈ Delta, e0 d = d ^ p0 ∨ e0 d = (d ^ p0)⁻¹)
    [IsMulCommutative Delta]
    {Up T C Q : Type} [Group Up] [Group T] [Finite T] [Group C]
    [Group Q] [Finite Q] [Group.IsPerfect Q]
    (Eup : Up →* Up) (central : Up →* JDGeom)
    (hcentralE : ∀ u, central (Eup u) = E (central u))
    (Bup Tup : Subgroup Up) (hBimage : Bup.map central = B)
    (hEupB : ∀ u ∈ Bup, Eup u ∈ Bup)
    (hcentralKernel : ∀ u, central u = 1 → u ∈ Tup)
    (hcentralCube : ∀ u, central u = 1 → u ^ 3 = 1)
    (hBtwo : ∀ u, u ∈ Bup → u ∈ Tup → ∃ n : ℕ, u ^ (2 ^ n) = 1)
    (S : Subgroup N)
    [(E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers e0).subtype S).Normal]
    (hSfixed : S = (((E6ZeroSameBSimpleLiftR55.splitFixed Eup (2 ^ a * m)).map central).comap jIncl))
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
  have jSurjective : Function.Surjective jPi := by
    rw [jPiIdentity]
    exact E7A1D6OriginalAdjointLangR56.originalProjection_surjective
      ZFbase ZK jq jF jFD jqF jUpFixed jDownFixed jZ jFZ
      jCenterPoints jCenterForward jLang jCenterDomain jqSurjective
  have hProjection (t : JGtilde) : jIncl (jPi t) = jq (jUpFixed t) := by
    rw [jPiIdentity]
    change ((jDownFixed.symm (jDownFixed
      (E7A1D6OriginalAdjointProjectionR56.fixedProjection jq jF jFD jqF
        (jUpFixed t)))) : JDGeom) = jq (jUpFixed t)
    exact congrArg
      (fun x : E8RealOddOriginalFixedQuotientR50.fixed jFD => (x : JDGeom))
      (jDownFixed.symm_apply_apply
        (E7A1D6OriginalAdjointProjectionR56.fixedProjection jq jF jFD jqF (jUpFixed t)))
  have hPointPhi (n : N) : jIncl (phiN n) = phiD (jIncl n) := by
    obtain ⟨t, rfl⟩ := jSurjective n
    calc
      jIncl (phiN (jPi t)) = jIncl (jPi (jPhiT t)) :=
        congrArg (fun n : N => jIncl n) (jPhiN t).symm
      _ = jq (jUpFixed (jPhiT t)) := hProjection (jPhiT t)
      _ = jq (phiUp (jUpFixed t)) := congrArg jq (hUpPhi t)
      _ = phiD (jq (jUpFixed t)) := hqPhi (jUpFixed t)
      _ = phiD (jIncl (jPi t)) := congrArg phiD (hProjection t).symm
  have hPointGamma (n : N) : jIncl (gammaN n) = gammaD (jIncl n) := by
    obtain ⟨t, rfl⟩ := jSurjective n
    calc
      jIncl (gammaN (jPi t)) = jIncl (jPi (jGammaT t)) :=
        congrArg (fun n : N => jIncl n) (jGammaN t).symm
      _ = jq (jUpFixed (jGammaT t)) := hProjection (jGammaT t)
      _ = jq (gammaUp (jUpFixed t)) := congrArg jq (hUpGamma t)
      _ = gammaD (jq (jUpFixed t)) := hqGamma (jUpFixed t)
      _ = gammaD (jIncl (jPi t)) := congrArg gammaD (hProjection t).symm
  have hcompat : ∀ n, jIncl (e0 n) = E (jIncl n) := by
    intro n
    rcases hgenerator with ⟨hp, he⟩ | ⟨hp, he⟩
    · rcases hEchoice with ⟨_, hE⟩ | ⟨hp', hE⟩
      · rw [he, hE]
        exact hPointPhi n
      · have hbad : (1 : ℕ) = 2 := hp.symm.trans hp'
        cases hbad
    · rcases hEchoice with ⟨hp', hE⟩ | ⟨_, hE⟩
      · have hbad : (2 : ℕ) = 1 := hp.symm.trans hp'
        cases hbad
      · rw [he, hE]
        change jIncl (gammaN (phiN n)) = gammaD (phiD (jIncl n))
        exact (hPointGamma (phiN n)).trans (congrArg gammaD (hPointPhi n))
  exact E6ZeroOrientedJordanGeometricPeriodR58.odd_split_from_original_jordan_series
    (jUnipotent := jUnipotent) (jInjective := jInjective) (jRational := jRational) (jBrauerU := jBrauerU)
    (jCoefficientLabel := jCoefficientLabel) (jLabel := jLabel) (jParameter := jParameter) (jOrder := jOrder)
    (jCommon := jCommon) (jordan := jordan) (jBrauerT := jBrauerT) (jExponent := jExponent)
    (jCoprime := jCoprime) (jRoot := jRoot) (jSV := jSV) (jZeta := jZeta)
    (jPrimitive := jPrimitive) (jDualTorus := jDualTorus) (jInTorus := jInTorus) (jConjugationLabel := jConjugationLabel)
    (jConjugation := jConjugation) (jInverter := jInverter) (jNormalizer := jNormalizer) (jInverse := jInverse)
    (jFlip := jFlip) (jPhiT := jPhiT) (jGammaT := jGammaT) (p0 := p0)
    (jField := jField) (jGraph := jGraph) (jPi := jPi) (jRho := jRho)
    (jInflate := jInflate) (phiN := phiN) (gammaN := gammaN) (jPhiN := jPhiN)
    (jGammaN := jGammaN) (ZFbase := ZFbase) (ZK := ZK) (jq := jq)
    (jF := jF) (jFD := jFD) (jqF := jqF) (jUpFixed := jUpFixed)
    (jDownFixed := jDownFixed) (jPiIdentity := jPiIdentity) (jZ := jZ) (jFZ := jFZ)
    (jCenterPoints := jCenterPoints) (jCenterForward := jCenterForward) (jLang := jLang) (jCenterDomain := jCenterDomain)
    (jqSurjective := jqSurjective) (jDualF := jDualF) (jDualFixed := jDualFixed) (jIdentity := jIdentity)
    (jCover := jCover) (jKernel := jKernel) (jCenterCriterion := jCenterCriterion) (jSemisimple := jSemisimple)
    (jComponentEmbedding := jComponentEmbedding) (label0 := label0) (horiented := horiented) (e0 := e0)
    (hgenerator := hgenerator) (a := a) (m := m) (ha := ha)
    (hm := hm) (horder := horder) (hbeta := hbeta) (hA := hA)
    (hNormal := hNormal) (hMiddle := hMiddle) (series := series) (label := label)
    (classOf := classOf) (parameter := parameter) (s := s) (hlabel := hlabel)
    (hparameter := hparameter) (d := d) (hparameterOrder := hparameterOrder) (hparameterDiv := hparameterDiv)
    (zeta := zeta) (hzeta := hzeta) (hSFT := hSFT) (hpartition := hpartition)
    (perm := perm) (hperm := hperm) (hkappa := hkappa) (hk := hk)
    (hcop := hcop) (residue := residue) (hpublished := hpublished) (Fdual := Fdual)
    (semisimple := semisimple) (Good := Good) (hgoodE6 := hgoodE6) (evaluate := evaluate)
    (zeta3 := zeta3) (h3 := h3) (b := b) (z := z)
    (hz := hz) (hz3 := hz3) (hs := hs) (hsemisimple := hsemisimple)
    (hfixed_1 := hfixed_1) (jDualMap := jDualMap) (jDualParameter := jDualParameter) (jUpSeries := jUpSeries)
    (jDownSeries := jDownSeries) (jCanonicalSeries := jCanonicalSeries) (jSemisimpleMap := jSemisimpleMap) (jSeriesIsotypy := jSeriesIsotypy)
    (jNormalDictionary := jNormalDictionary) (componentOrder := componentOrder) (hcomponent := hcomponent) (CEblocks := CEblocks)
    (hblocks := hblocks) (hCEpublished := hCEpublished) (E := E) (phiD := phiD)
    (gammaD := gammaD) (hFsplit := hFsplit) (hGraphTwo := hGraphTwo) (hGraphField := hGraphField)
    (hEchoice := hEchoice) (hcompat := hcompat) (B := B) (BFbase := BFbase)
    (Bmodel := Bmodel) (Bfrobenius := Bfrobenius) (Bpoints := Bpoints) (Bforward := Bforward)
    (BDomain := BDomain) (hp := hp) (hp5 := hp5) (hK := hK)
    (j0 := j0) (hker := hker) (hjB := hjB) (hEj := hEj)
    (hEB := hEB) (Delta := Delta) (hcentral := hcentral) (hinter := hinter)
    (hdiagonal := hdiagonal) (Eup := Eup) (central := central) (hcentralE := hcentralE)
    (Bup := Bup) (Tup := Tup) (hBimage := hBimage) (hEupB := hEupB)
    (hcentralKernel := hcentralKernel) (hcentralCube := hcentralCube) (hBtwo := hBtwo) (S := S)
    (hSfixed := hSfixed) (boundary := boundary) (torus := torus) (connecting := connecting)
    (hnaturality := hnaturality) (honto := honto) (hcard := hcard) (P := P)
    (hSkernel := hSkernel) (hDeltaModel := hDeltaModel) (hnoncomm := hnoncomm) (chi := chi)
    (hrestrict := hrestrict) (hchiField := hchiField) (jAut := jAut) (hjAut := hjAut)
    (hconj := hconj) (gamma := gamma) (hgammaS := hgammaS) (hform := hform)
    (piQ := piQ) (hpiQ := hpiQ) (hkerQ := hkerQ) (chiQ := chiQ)
    (hinflate := hinflate) (lift := lift) (hlift := hlift) (hSub := hSub)
    (hBB := hBB) (hBU := hBU)

include jInjective jRational jLabel jOrder jCommon jCoprime jRoot jSV jPrimitive
  jInTorus jConjugation jNormalizer jInverse jFlip jField jGraph jInflate jPhiN jGammaN
  jPiIdentity jCenterForward jLang jCenterDomain jqSurjective
  jCenterCriterion jComponentEmbedding jKernel in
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
    (jSemisimpleMap : ∀ t : G, semisimple t →
      jSemisimple (jDualFixed (jDualMap t)).val)
    (jSeriesIsotypy : ∀ t : G, semisimple t → Fdual t = t →
      rationalCentralizerCondition jDualF jIdentity (jDualFixed (jDualMap t)).val →
      ∀ theta ∈ jUpSeries (jDualMap t),
        ∃ psi ∈ jDownSeries t, ∀ x, theta x = psi (jPi x))
    (jNormalDictionary : ∀ t (r : OrdinaryIrreducibleCharacter N),
      Irr.ofOrdinary r ∈ jDownSeries t → embedded e0 r ∈ series (classOf t))
    (componentOrder : ℕ)
    (hcomponent : componentOrder ∣ 3)
    (CEblocks : ∀ (ell : ℕ) (hell : ell.Prime),
      Label → Set (ModularBlocks.Block (residue ell hell).field (normal e0)))
    (hblocks : ∀ (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis],
      (∀ psi : Irr (normal e0), ∃ n : ℕ,
        ∃ R : Representation Fbasis (normal e0) (Fin n → Fbasis),
          ∀ x, (R.character x : ℂ) = psi x) →
      ∀ (ell : ℕ) (hell : ell.Prime) (t : Label),
        CEblocks ell hell t = E6ZeroRationalUpperR54.seriesBlocks
          (residue ell hell) Fbasis (series t))
    (hCEpublished : ∀ (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis],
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
    (E : JDGeom →* JDGeom)
    (phiD : JDGeom →* JDGeom) (gammaD : MulAut JDGeom)
    (hFsplit : ∀ x : JDGeom, phiD^[2 ^ a * m] x = jFD x)
    (hGraphTwo : Function.Involutive (gammaD : JDGeom → JDGeom))
    (hGraphField : Function.Commute (gammaD : JDGeom → JDGeom)
      (phiD : JDGeom → JDGeom))
    (hEchoice : E = gammaD.toMonoidHom.comp phiD)
    (phiUp : JGeom →* JGeom) (gammaUp : MulAut JGeom)
    (hUpPhi : ∀ t : JGtilde, (jUpFixed (jPhiT t) : JGeom) = phiUp (jUpFixed t))
    (hUpGamma : ∀ t : JGtilde, (jUpFixed (jGammaT t) : JGeom) = gammaUp (jUpFixed t))
    (hqPhi : ∀ x : JGeom, jq (phiUp x) = phiD (jq x))
    (hqGamma : ∀ x : JGeom, jq (gammaUp x) = gammaD (jq x))
    (B : Subgroup JDGeom)
    (BFbase : Type) [Field BFbase] [Fintype BFbase] [Algebra BFbase ZK]
    (Bmodel : Grp (Over (Spec (CommRingCat.of ZK)))) (Bfrobenius : End Bmodel)
    (Bpoints : (AlgebraicSchemeActionR8.base ZK ⟶ Bmodel.X) ≃* B)
    (Bforward : ∀ x,
      (Bpoints (GroupSchemeFixedPointActionR8.pointEnd ZK Bfrobenius x) : JDGeom) =
        E^[2 ^ a * m] (Bpoints x))
    (BDomain : FiniteModelSteinbergR11.Domain BFbase ZK Bmodel Bfrobenius)
    (u t : N) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hut : Commute u t) (huB : jIncl u ∈ B) (htB : jIncl t ∈ B)
    (hEu : E (jIncl u) = jIncl u) (hEt : E (jIncl t) = jIncl t)
    (hEB : ∀ z ∈ B, E z ∈ B) (Delta : Subgroup N)
    (hcentral : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (jIncl d))
    (hinter : B ⊓ Delta.map jIncl = ⊥)
    (hdiagonal : ∀ d ∈ Delta, e0 d = d ^ 2 ∨ e0 d = (d ^ 2)⁻¹)
    [IsMulCommutative Delta]
    {Up T C Q : Type} [Group Up] [Group T] [Finite T] [Group C]
    [Group Q] [Finite Q] [Group.IsPerfect Q]
    (Eup : Up →* Up) (central : Up →* JDGeom)
    (hcentralE : ∀ u, central (Eup u) = E (central u))
    (Bup Tup : Subgroup Up) (hBimage : Bup.map central = B)
    (hEupB : ∀ u ∈ Bup, Eup u ∈ Bup)
    (hcentralKernel : ∀ u, central u = 1 → u ∈ Tup)
    (hcentralCube : ∀ u, central u = 1 → u ^ 3 = 1)
    (hBtwo : ∀ u, u ∈ Bup → u ∈ Tup → ∃ n : ℕ, u ^ (2 ^ n) = 1)
    (S : Subgroup N)
    [(E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers e0).subtype S).Normal]
    (hSfixed : S = (((E6ZeroSameBSimpleLiftR55.splitFixed Eup (2 ^ a * m)).map central).comap jIncl))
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
  have jSurjective : Function.Surjective jPi := by
    rw [jPiIdentity]
    exact E7A1D6OriginalAdjointLangR56.originalProjection_surjective
      ZFbase ZK jq jF jFD jqF jUpFixed jDownFixed jZ jFZ
      jCenterPoints jCenterForward jLang jCenterDomain jqSurjective
  have hProjection (t : JGtilde) : jIncl (jPi t) = jq (jUpFixed t) := by
    rw [jPiIdentity]
    change ((jDownFixed.symm (jDownFixed
      (E7A1D6OriginalAdjointProjectionR56.fixedProjection jq jF jFD jqF
        (jUpFixed t)))) : JDGeom) = jq (jUpFixed t)
    exact congrArg
      (fun x : E8RealOddOriginalFixedQuotientR50.fixed jFD => (x : JDGeom))
      (jDownFixed.symm_apply_apply
        (E7A1D6OriginalAdjointProjectionR56.fixedProjection jq jF jFD jqF (jUpFixed t)))
  have hPointPhi (n : N) : jIncl (phiN n) = phiD (jIncl n) := by
    obtain ⟨t, rfl⟩ := jSurjective n
    calc
      jIncl (phiN (jPi t)) = jIncl (jPi (jPhiT t)) :=
        congrArg (fun n : N => jIncl n) (jPhiN t).symm
      _ = jq (jUpFixed (jPhiT t)) := hProjection (jPhiT t)
      _ = jq (phiUp (jUpFixed t)) := congrArg jq (hUpPhi t)
      _ = phiD (jq (jUpFixed t)) := hqPhi (jUpFixed t)
      _ = phiD (jIncl (jPi t)) := congrArg phiD (hProjection t).symm
  have hPointGamma (n : N) : jIncl (gammaN n) = gammaD (jIncl n) := by
    obtain ⟨t, rfl⟩ := jSurjective n
    calc
      jIncl (gammaN (jPi t)) = jIncl (jPi (jGammaT t)) :=
        congrArg (fun n : N => jIncl n) (jGammaN t).symm
      _ = jq (jUpFixed (jGammaT t)) := hProjection (jGammaT t)
      _ = jq (gammaUp (jUpFixed t)) := congrArg jq (hUpGamma t)
      _ = gammaD (jq (jUpFixed t)) := hqGamma (jUpFixed t)
      _ = gammaD (jIncl (jPi t)) := congrArg gammaD (hProjection t).symm
  have hcompat : ∀ n, jIncl (e0 n) = E (jIncl n) := by
    intro n
    rw [hgenerator, hEchoice]
    change jIncl (gammaN (phiN n)) = gammaD (phiD (jIncl n))
    exact (hPointGamma (phiN n)).trans (congrArg gammaD (hPointPhi n))
  exact E6ZeroOrientedJordanGeometricPeriodR58.two_split_from_original_jordan_series
    (jUnipotent := jUnipotent) (jInjective := jInjective) (jRational := jRational) (jBrauerU := jBrauerU)
    (jCoefficientLabel := jCoefficientLabel) (jLabel := jLabel) (jParameter := jParameter) (jOrder := jOrder)
    (jCommon := jCommon) (jordan := jordan) (jBrauerT := jBrauerT) (jExponent := jExponent)
    (jCoprime := jCoprime) (jRoot := jRoot) (jSV := jSV) (jZeta := jZeta)
    (jPrimitive := jPrimitive) (jDualTorus := jDualTorus) (jInTorus := jInTorus) (jConjugationLabel := jConjugationLabel)
    (jConjugation := jConjugation) (jInverter := jInverter) (jNormalizer := jNormalizer) (jInverse := jInverse)
    (jFlip := jFlip) (jPhiT := jPhiT) (jGammaT := jGammaT) (p0 := p0)
    (jField := jField) (jGraph := jGraph) (jPi := jPi) (jRho := jRho)
    (jInflate := jInflate) (phiN := phiN) (gammaN := gammaN) (jPhiN := jPhiN)
    (jGammaN := jGammaN) (ZFbase := ZFbase) (ZK := ZK) (jq := jq)
    (jF := jF) (jFD := jFD) (jqF := jqF) (jUpFixed := jUpFixed)
    (jDownFixed := jDownFixed) (jPiIdentity := jPiIdentity) (jZ := jZ) (jFZ := jFZ)
    (jCenterPoints := jCenterPoints) (jCenterForward := jCenterForward) (jLang := jLang) (jCenterDomain := jCenterDomain)
    (jqSurjective := jqSurjective) (jDualF := jDualF) (jDualFixed := jDualFixed) (jIdentity := jIdentity)
    (jCover := jCover) (jKernel := jKernel) (jCenterCriterion := jCenterCriterion) (jSemisimple := jSemisimple)
    (jComponentEmbedding := jComponentEmbedding) (label0 := label0) (horiented := horiented) (e0 := e0)
    (hchar2 := hchar2) (hgenerator := hgenerator) (a := a) (m := m)
    (ha := ha) (hm := hm) (horder := horder) (hbeta := hbeta)
    (hA := hA) (hNormal := hNormal) (hMiddle := hMiddle) (series := series)
    (label := label) (classOf := classOf) (parameter := parameter) (s := s)
    (hlabel := hlabel) (hparameter := hparameter) (d := d) (hparameterOrder := hparameterOrder)
    (hparameterDiv := hparameterDiv) (zeta := zeta) (hzeta := hzeta) (hSFT := hSFT)
    (hpartition := hpartition) (perm := perm) (hperm := hperm) (residue := residue)
    (hpublished := hpublished) (Fdual := Fdual) (semisimple := semisimple) (Good := Good)
    (hgoodE6 := hgoodE6) (evaluate := evaluate) (zeta3 := zeta3) (h3 := h3)
    (b := b) (z := z) (hz := hz) (hz3 := hz3)
    (hs := hs) (hsemisimple := hsemisimple) (hfixed_1 := hfixed_1) (jDualMap := jDualMap)
    (jDualParameter := jDualParameter) (jUpSeries := jUpSeries) (jDownSeries := jDownSeries) (jCanonicalSeries := jCanonicalSeries)
    (jSemisimpleMap := jSemisimpleMap) (jSeriesIsotypy := jSeriesIsotypy) (jNormalDictionary := jNormalDictionary) (componentOrder := componentOrder)
    (hcomponent := hcomponent) (CEblocks := CEblocks) (hblocks := hblocks) (hCEpublished := hCEpublished)
    (E := E) (phiD := phiD) (gammaD := gammaD) (hFsplit := hFsplit)
    (hGraphTwo := hGraphTwo) (hGraphField := hGraphField) (hEchoice := hEchoice) (hcompat := hcompat)
    (B := B) (BFbase := BFbase) (Bmodel := Bmodel) (Bfrobenius := Bfrobenius)
    (Bpoints := Bpoints) (Bforward := Bforward) (BDomain := BDomain) (u := u)
    (t := t) (hu := hu) (ht := ht) (hut := hut)
    (huB := huB) (htB := htB) (hEu := hEu) (hEt := hEt)
    (hEB := hEB) (Delta := Delta) (hcentral := hcentral) (hinter := hinter)
    (hdiagonal := hdiagonal) (Eup := Eup) (central := central) (hcentralE := hcentralE)
    (Bup := Bup) (Tup := Tup) (hBimage := hBimage) (hEupB := hEupB)
    (hcentralKernel := hcentralKernel) (hcentralCube := hcentralCube) (hBtwo := hBtwo) (S := S)
    (hSfixed := hSfixed) (boundary := boundary) (torus := torus) (connecting := connecting)
    (hnaturality := hnaturality) (honto := honto) (hcard := hcard) (P := P)
    (hSkernel := hSkernel) (hDeltaModel := hDeltaModel) (hnoncomm := hnoncomm) (chi := chi)
    (hrestrict := hrestrict) (hchiField := hchiField) (jAut := jAut) (hjAut := hjAut)
    (hconj := hconj) (gamma := gamma) (hgammaS := hgammaS) (hform := hform)
    (piQ := piQ) (hpiQ := hpiQ) (hkerQ := hkerQ) (chiQ := chiQ)
    (hinflate := hinflate) (lift := lift) (hlift := hlift) (hSub := hSub)
    (hBB := hBB) (hBU := hBU)

end Feit.E6ZeroOrientedJordanPointCompatibilityR58
