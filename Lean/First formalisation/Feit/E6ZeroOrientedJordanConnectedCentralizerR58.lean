import Feit.E6ZeroOrientedJordanFixedQuotientR58

/-! Original E6 pairs with the SAME dual rational-centralizer condition derived.
The existing centre Domain gives connectedness of the actual WHOLE centre.
The precise GM1.5.22 duality attachment identifies a trivial fundamental
group with the POINT kernel of the same simply connected derived cover.
The GM2.2.14 component embedding then kills every centralizer component.
The parent receives the literal rational inclusion predicate, not a supplied
jConnectedAt. The actual whole-centre/dual/identity-component interpretations
are structural applicability of the precise cited inputs, never inhabitants
asserted here. Inseparable scheme kernels are not claimed trivial. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedJordanConnectedCentralizerR58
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

/-- The literal condition in SFTV Lemma4.9 at an actual geometric point.
I t is the point subgroup of the identity component inside the full centralizer. -/
def rationalCentralizerCondition {D : Type*} [Group D] (F : D →* D)
    (I : (t : D) → Subgroup (Subgroup.centralizer ({t} : Set D))) (t : D) : Prop :=
  ∀ x : D, F x = x → ∀ hx : x ∈ Subgroup.centralizer ({t} : Set D),
    (⟨x, hx⟩ : Subgroup.centralizer ({t} : Set D)) ∈ I t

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
  letI : Subsingleton Fundamental :=
    jCenterCriterion jCenterDomain.2.2.2.2.1
  have hKernel : ∀ x y : jCover.ker, x = y := by
    intro x y
    exact jKernel.injective (Subsingleton.elim _ _)
  have hSemi : jSemisimple (jDualFixed jParameter).val := by
    rw [← jDualParameter]
    exact jSemisimpleMap s hsemisimple
  have jConnectedAt : rationalCentralizerCondition jDualF jIdentity
      (jDualFixed jParameter).val := by
    intro x hxF hx
    obtain ⟨e, he⟩ := jComponentEmbedding (jDualFixed jParameter).val hSemi
    apply (QuotientGroup.eq_one_iff
      (⟨x, hx⟩ : Subgroup.centralizer ({(jDualFixed jParameter).val} : Set JDualGeom))).mp
    exact he (hKernel _ _)
  exact E6ZeroOrientedJordanFixedQuotientR58.odd_split_from_original_jordan_series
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
    (jqSurjective := jqSurjective) (label0 := label0) (horiented := horiented) (e0 := e0)
    (hgenerator := hgenerator) (a := a) (m := m) (ha := ha)
    (hm := hm) (horder := horder) (hbeta := hbeta) (hA := hA)
    (hNormal := hNormal) (hMiddle := hMiddle) (series := series) (label := label)
    (classOf := classOf) (parameter := parameter) (s := s) (hlabel := hlabel)
    (hparameter := hparameter) (d := d) (hparameterOrder := hparameterOrder) (hparameterDiv := hparameterDiv)
    (zeta := zeta) (hzeta := hzeta) (hSFT := hSFT) (hpartition := hpartition)
    (perm := perm) (hperm := hperm) (Fbasis := Fbasis) (hkappa := hkappa)
    (hk := hk) (hcop := hcop) (residue := residue) (hpublished := hpublished)
    (Fdual := Fdual) (semisimple := semisimple) (Good := Good) (hgoodE6 := hgoodE6)
    (evaluate := evaluate) (zeta3 := zeta3) (h3 := h3) (b := b)
    (z := z) (hz := hz) (hz3 := hz3) (hs := hs)
    (hsemisimple := hsemisimple) (hfixed_1 := hfixed_1) (jDualMap := jDualMap) (jDualParameter := jDualParameter)
    (jUpSeries := jUpSeries) (jDownSeries := jDownSeries) (jCanonicalSeries := jCanonicalSeries) (jConnected := (fun u => rationalCentralizerCondition jDualF jIdentity (jDualFixed u).val))
    (jConnectedAt := jConnectedAt) (jSeriesIsotypy := jSeriesIsotypy) (jNormalDictionary := jNormalDictionary) (componentOrder := componentOrder)
    (hcomponent := hcomponent) (hmodels := hmodels) (CEblocks := CEblocks) (hblocks := hblocks)
    (hCEpublished := hCEpublished) (E := E) (i := i) (hi := hi)
    (hcompat := hcompat) (hfixed := hfixed) (B := B) (hLangB := hLangB)
    (hp := hp) (hp5 := hp5) (hK := hK) (j0 := j0)
    (hker := hker) (hjB := hjB) (hEj := hEj) (hEB := hEB)
    (Delta := Delta) (hcentral := hcentral) (hinter := hinter) (hdiagonal := hdiagonal)
    (Eup := Eup) (central := central) (hcentralE := hcentralE) (Bup := Bup)
    (Tup := Tup) (hBimage := hBimage) (hEupB := hEupB) (hcentralKernel := hcentralKernel)
    (hcentralCube := hcentralCube) (hBtwo := hBtwo) (S := S) (hSfixed := hSfixed)
    (boundary := boundary) (torus := torus) (connecting := connecting) (hnaturality := hnaturality)
    (honto := honto) (hcard := hcard) (P := P) (hSkernel := hSkernel)
    (hDeltaModel := hDeltaModel) (hnoncomm := hnoncomm) (chi := chi) (hrestrict := hrestrict)
    (hchiField := hchiField) (jAut := jAut) (hjAut := hjAut) (hconj := hconj)
    (gamma := gamma) (hgammaS := hgammaS) (hform := hform) (piQ := piQ)
    (hpiQ := hpiQ) (hkerQ := hkerQ) (chiQ := chiQ) (hinflate := hinflate)
    (lift := lift) (hlift := hlift) (hSub := hSub) (hBB := hBB)
    (hBU := hBU)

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
  letI : Subsingleton Fundamental :=
    jCenterCriterion jCenterDomain.2.2.2.2.1
  have hKernel : ∀ x y : jCover.ker, x = y := by
    intro x y
    exact jKernel.injective (Subsingleton.elim _ _)
  have hSemi : jSemisimple (jDualFixed jParameter).val := by
    rw [← jDualParameter]
    exact jSemisimpleMap s hsemisimple
  have jConnectedAt : rationalCentralizerCondition jDualF jIdentity
      (jDualFixed jParameter).val := by
    intro x hxF hx
    obtain ⟨e, he⟩ := jComponentEmbedding (jDualFixed jParameter).val hSemi
    apply (QuotientGroup.eq_one_iff
      (⟨x, hx⟩ : Subgroup.centralizer ({(jDualFixed jParameter).val} : Set JDualGeom))).mp
    exact he (hKernel _ _)
  exact E6ZeroOrientedJordanFixedQuotientR58.two_split_from_original_jordan_series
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
    (jqSurjective := jqSurjective) (label0 := label0) (horiented := horiented) (e0 := e0)
    (hchar2 := hchar2) (hgenerator := hgenerator) (a := a) (m := m)
    (ha := ha) (hm := hm) (horder := horder) (hbeta := hbeta)
    (hA := hA) (hNormal := hNormal) (hMiddle := hMiddle) (series := series)
    (label := label) (classOf := classOf) (parameter := parameter) (s := s)
    (hlabel := hlabel) (hparameter := hparameter) (d := d) (hparameterOrder := hparameterOrder)
    (hparameterDiv := hparameterDiv) (zeta := zeta) (hzeta := hzeta) (hSFT := hSFT)
    (hpartition := hpartition) (perm := perm) (hperm := hperm) (Fbasis := Fbasis)
    (residue := residue) (hpublished := hpublished) (Fdual := Fdual) (semisimple := semisimple)
    (Good := Good) (hgoodE6 := hgoodE6) (evaluate := evaluate) (zeta3 := zeta3)
    (h3 := h3) (b := b) (z := z) (hz := hz)
    (hz3 := hz3) (hs := hs) (hsemisimple := hsemisimple) (hfixed_1 := hfixed_1)
    (jDualMap := jDualMap) (jDualParameter := jDualParameter) (jUpSeries := jUpSeries) (jDownSeries := jDownSeries)
    (jCanonicalSeries := jCanonicalSeries) (jConnected := (fun u => rationalCentralizerCondition jDualF jIdentity (jDualFixed u).val)) (jConnectedAt := jConnectedAt) (jSeriesIsotypy := jSeriesIsotypy)
    (jNormalDictionary := jNormalDictionary) (componentOrder := componentOrder) (hcomponent := hcomponent) (hmodels := hmodels)
    (CEblocks := CEblocks) (hblocks := hblocks) (hCEpublished := hCEpublished) (E := E)
    (i := i) (hi := hi) (hcompat := hcompat) (hfixed := hfixed)
    (B := B) (hLangB := hLangB) (u := u) (t := t)
    (hu := hu) (ht := ht) (hut := hut) (huB := huB)
    (htB := htB) (hEu := hEu) (hEt := hEt) (hEB := hEB)
    (Delta := Delta) (hcentral := hcentral) (hinter := hinter) (hdiagonal := hdiagonal)
    (Eup := Eup) (central := central) (hcentralE := hcentralE) (Bup := Bup)
    (Tup := Tup) (hBimage := hBimage) (hEupB := hEupB) (hcentralKernel := hcentralKernel)
    (hcentralCube := hcentralCube) (hBtwo := hBtwo) (S := S) (hSfixed := hSfixed)
    (boundary := boundary) (torus := torus) (connecting := connecting) (hnaturality := hnaturality)
    (honto := honto) (hcard := hcard) (P := P) (hSkernel := hSkernel)
    (hDeltaModel := hDeltaModel) (hnoncomm := hnoncomm) (chi := chi) (hrestrict := hrestrict)
    (hchiField := hchiField) (jAut := jAut) (hjAut := hjAut) (hconj := hconj)
    (gamma := gamma) (hgammaS := hgammaS) (hform := hform) (piQ := piQ)
    (hpiQ := hpiQ) (hkerQ := hkerQ) (chiQ := chiQ) (hinflate := hinflate)
    (lift := lift) (hlift := hlift) (hSub := hSub) (hBB := hBB)
    (hBU := hBU)

end Feit.E6ZeroOrientedJordanConnectedCentralizerR58
