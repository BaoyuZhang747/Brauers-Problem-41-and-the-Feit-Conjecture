import Feit.EvenSymplecticNormalizedMatchedPrefixR67
import Feit.EvenSymplecticNormalizedNormalComparisonR66
import Feit.EvenSymplecticNonidentityNormalizedR66
import Feit.ExceptionalProperLeviCyclicRelationR33
import Feit.G2OriginalSelectedAmbientR31
import Feit.CyclotomicMatchedCharacterTransport

/-! Original chosen caller with its exact independently audited cached prefix. -/
noncomputable section
set_option Elab.async false
set_option stderrAsMessages false

namespace Feit.EvenSymplecticNormalizedMatchedR67
open CyclicAutomorphismAmbient VirtualFiberProduct
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientOrbitR8 HomogeneousQuotientTranslationsR8
open ClassicalCompactSupportInterfaceR8 CyclicAutomorphismAmbient
open CyclicQuotientActionExtension CategoricalSkewAmbientActionR8
open CategoricalSkewAmbientCommutationR8 CategoricalSkewRadicalActionR8
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open GroupSchemeConjugatedFixedInclusionR12 VirtualFiberProduct
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj BigOperators
open EvenSymplecticNonidentityGeneratorR66
open E6O7AlgebraicSeriesPairR45 EvenDOriginalPairLiftR50
open EvenDOriginalCharacterRootR50 SelectorStabilizerGeometryR2
open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemePointEndPowerR11 GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open GroupSchemeLangConjugateR12 GroupSchemeNormTransportR12
open FiniteModelFixedActionR12 FiniteModelFixedInclusionR12
open GroupSchemeConjugatedFixedInclusionR12 VirtualFiberProduct

local macro "retainedCyclicLowerEquiv" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedNormalComparisonR66
    `Feit.EvenSymplecticNormalizedNormalComparisonR66.cyclicLowerEquiv))

local macro "retainedTailAction" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedNormalComparisonR66
    `Feit.EvenSymplecticNormalizedNormalComparisonR66.tailAction))

local macro "retainedImageFamilyNormalizes" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedNormalComparisonR66
    `Feit.EvenSymplecticNormalizedNormalComparisonR66.imageFamily_normalizes))

local macro "retainedTerminalSquare" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedNormalComparisonR66
    `Feit.EvenSymplecticNormalizedNormalComparisonR66.terminal_square))

local macro "retainedPositiveReturn" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedNormalComparisonR66
    `Feit.EvenSymplecticNormalizedNormalComparisonR66.positive_return))

attribute [local instance] overFiniteLimits groupFiniteLimits
attribute [local irreducible] CachedPrefix.originalCharacterWitness

local macro "matched_from_original_geometry" : term =>
  pure (Lean.mkCIdent `Feit.EvenSymplecticNormalizedMatchedR67.CachedPrefix.matchedFromOriginalGeometry)

local macro "original_character_witness" : term =>
  pure (Lean.mkCIdent `Feit.EvenSymplecticNormalizedMatchedR67.CachedPrefix.originalCharacterWitness)

local macro "original_point_fixed" : term =>
  pure (Lean.mkCIdent `Feit.EvenSymplecticNormalizedMatchedR67.CachedPrefix.originalPointFixed)

-- Exact already-audited projections of the SAME cached normalization witness.
local macro "retainedWitnessU" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedMatchedPrefixR67
    `Feit.EvenSymplecticNormalizedMatchedR67.NormalizedCharacterWitness.u))

local macro "retainedWitnessB" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedMatchedPrefixR67
    `Feit.EvenSymplecticNormalizedMatchedR67.NormalizedCharacterWitness.b))

local macro "retainedWitnessBeta" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedMatchedPrefixR67
    `Feit.EvenSymplecticNormalizedMatchedR67.NormalizedCharacterWitness.beta))

local macro "retainedWitnessOriginalMembership" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedMatchedPrefixR67
    `Feit.EvenSymplecticNormalizedMatchedR67.NormalizedCharacterWitness.originalMembership))

local macro "retainedWitnessStrictOrder" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedMatchedPrefixR67
    `Feit.EvenSymplecticNormalizedMatchedR67.NormalizedCharacterWitness.strictOrder))

local macro "retainedWitnessStable" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedMatchedPrefixR67
    `Feit.EvenSymplecticNormalizedMatchedR67.NormalizedCharacterWitness.stable))

local macro "retainedWitnessLowerSelected" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedMatchedPrefixR67
    `Feit.EvenSymplecticNormalizedMatchedR67.NormalizedCharacterWitness.lowerSelected))

local macro "retainedWitnessBetaField" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedMatchedPrefixR67
    `Feit.EvenSymplecticNormalizedMatchedR67.NormalizedCharacterWitness.betaField))

local macro "retainedWitnessBetaFixed" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedMatchedPrefixR67
    `Feit.EvenSymplecticNormalizedMatchedR67.NormalizedCharacterWitness.betaFixed))

local macro "retainedWitnessSigned" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedMatchedPrefixR67
    `Feit.EvenSymplecticNormalizedMatchedR67.NormalizedCharacterWitness.signed))

private def intersectionProductQuotient
    (k D : Type) [Field k] [Fintype D]
    (G H J : D → Grp (Over (Spec (CommRingCat.of k))))
    (i : ∀ d, H d ⟶ G d) (j : ∀ d, J d ⟶ G d) :=
  QuotientData k (∏ᶜ G) (∏ᶜ fun d => pullback (i d) (j d))
    (HomogeneousQuotientFiniteProductR8.inclusion k D G
      (fun d => pullback (i d) (j d))
      (fun d => pullback.fst (i d) (j d) ≫ i d))

private def constantProductClosed
    (k : Type) [Field k]
    (G H : Grp (Over (Spec (CommRingCat.of k)))) (i : H ⟶ G) (r : ℕ) : Prop :=
  IsClosedImmersion (SkewEndomorphismNaturalityR8.productMap i r).hom.hom.left

private def constantProductQuotient
    (k : Type) [Field k]
    (G H : Grp (Over (Spec (CommRingCat.of k)))) (i : H ⟶ G) (r : ℕ) :=
  QuotientData k (CyclicEndomorphismFixedR8.product G r)
    (CyclicEndomorphismFixedR8.product H r)
    (SkewEndomorphismNaturalityR8.productMap i r)

private def constantTargetQuotient
    (k : Type) [Field k]
    (G J : Grp (Over (Spec (CommRingCat.of k)))) (r : ℕ)
    (j : J ⟶ CyclicEndomorphismFixedR8.product G r) :=
  QuotientData k (CyclicEndomorphismFixedR8.product G r) J j

section OriginalCaller
variable
    (K : Type) [Field K] [Fintype K] [CharP K 2]
    (rankN f : ℕ) (hn : 3≤rankN) (hf : 0<f) (hcard : Nat.card K=2^f)
    (hFieldOrder : orderOf (fieldGenerator K rankN)=f)
    (hAut : ∀ a : MulAut (symplecticGroup K rankN),
      ∃ v : symplecticGroup K rankN, ∃ z : Subgroup.zpowers (fieldGenerator K rankN),
        a=MulAut.conj v*z.val)
    (hOuter : ∀ z : Subgroup.zpowers (fieldGenerator K rankN),
      z.val∈(MulAut.conj : symplecticGroup K rankN →* MulAut (symplecticGroup K rankN)).range → z=1)
    {G : Type*} [Group G]
    {X T D Q Qstar : Type} [Group T] [Group D] [Group Q] [Group Qstar]
    [MulAction (MulAut (symplecticGroup K rankN)) X]
    (x : X) (M : Subgroup (symplecticGroup K rankN))
    (lower : MulAction.stabilizer (MulAut (symplecticGroup K rankN)) x →* MulAut M)
    (dualLevi : X → Subgroup T) (i : D →* T) (s : T) (hs : s≠1)
    (hcentral : dualLevi x=Subgroup.centralizer ({s} : Set T))
    (globalSeries : T → Set (Irr (symplecticGroup K rankN)))
    (rationalSeries : T → Set (Irr M))
    (phiStar : MulAut T) (chi : Irr (symplecticGroup K rankN))
    (hchi : chi∈globalSeries s)
    (hfieldCovariance : ∀ k t psi, psi∈globalSeries t ↔
      Irr.automorphism (fieldGenerator K rankN ^ k) psi∈globalSeries ((phiStar^k) t))
    (hpartition : ∀ t u, (∃ psi, psi∈globalSeries t ∧ psi∈globalSeries u) →
      ∃ d : D, t=i d*u*(i d)⁻¹)
    (hdual : ∀ k, dualLevi ((fieldGenerator K rankN ^ k) • x)=
      (dualLevi x).map (phiStar^k).toMonoidHom)
    (hclasses : ∀ a b : X,
      (∃ d : D, dualLevi a=(dualLevi b).map (MulAut.conj (i d)).toMonoidHom) →
        ∃ v : symplecticGroup K rankN, a=MulAut.conj v • b)
    (dualAction : MulAction.stabilizer (MulAut (symplecticGroup K rankN)) x → MulAut T)
    (hdualNormalizer : ∀ a : MulAction.stabilizer (MulAut (symplecticGroup K rankN)) x,
      dualLevi (a.val • x)=(dualLevi x).map (dualAction a).toMonoidHom)
    (hglobalCovariance : ∀ a t psi, psi∈globalSeries t ↔
      Irr.automorphism a.val psi∈globalSeries (dualAction a t))
    (hcovariance : ∀ a t psi, psi∈rationalSeries t ↔
      Irr.automorphism (lower a) psi∈rationalSeries (dualAction a t))
    (Fstar : T →* T)
    (hrational : ∀ z, Fstar z=z → ∀ t,
      rationalSeries (z*t*z⁻¹)=rationalSeries t)
    (q : primalNormalizer (S := symplecticGroup K rankN) x →* Q)
    (hq : Function.Surjective q)
    (qstar : ((Subgroup.normalizer (dualLevi x : Set T)).comap i) →* Qstar)
    (duality : Q ≃* Qstar)
    (hrepresentative : ∀ v : primalNormalizer (S := symplecticGroup K rankN) x,
      ∀ d : ((Subgroup.normalizer (dualLevi x : Set T)).comap i),
      duality (q v)=qstar d → ∃ l : dualLevi x, Fstar (l : T)=(l : T) ∧
        ∀ t∈dualLevi x, dualAction ⟨MulAut.conj (v : symplecticGroup K rankN),v.property⟩ t=
          ((l : T)*i (d : D))*t*(((l : T)*i (d : D))⁻¹))
    (hqker : q.ker=M.comap (primalNormalizer (S := symplecticGroup K rankN) x).subtype)
    (hqstar : Function.Surjective qstar)
    (hqstarKer : qstar.ker=(dualLevi x).comap
      (i.comp ((Subgroup.normalizer (dualLevi x : Set T)).comap i).subtype))
    (hLeviInner : ∀ m : M,
      MulAut.conj (m : symplecticGroup K rankN)∈
        MulAction.stabilizer (MulAut (symplecticGroup K rankN)) x)
    (hLowerInner : ∀ m : M,
      lower ⟨MulAut.conj (m : symplecticGroup K rankN),hLeviInner m⟩=MulAut.conj m)
    (hnonempty : ∃ psi, psi∈rationalSeries s)
    (hLowerPartition : ∀ d : ((Subgroup.normalizer (dualLevi x : Set T)).comap i),
      (∃ psi, psi∈rationalSeries (i (d : D)*s*(i (d : D))⁻¹) ∧
        psi∈rationalSeries s) →
        ∃ l : (dualLevi x).comap
          (i.comp ((Subgroup.normalizer (dualLevi x : Set T)).comap i).subtype),
          i (d : D)*s*(i (d : D))⁻¹=i (l.val : D)*s*(i (l.val : D))⁻¹)
    (frob : MulAut G) (e : symplecticGroup K rankN →* G)
    (he : Function.Injective e)
    (hfixed : ∀ g : G, (frob^f) g=g ↔ ∃ v : symplecticGroup K rankN, e v=g)
    (hphi : ∀ v : symplecticGroup K rankN, e (fieldGenerator K rankN v)=frob (e v))
    (primalLevi : X → Subgroup G)
    (hLevi : ∀ v : symplecticGroup K rankN, e v∈primalLevi x ↔ v∈M)
    (hLeviAction : ∀ k (y : symplecticGroup K rankN),
      primalLevi ((MulAut.conj y*fieldGenerator K rankN ^ k) • x)=
        (primalLevi x).map (MulAut.conj (e y)*frob^k).toMonoidHom)
    (hFstable : (primalLevi x).map (frob^f).toMonoidHom=primalLevi x)
    (hLangLevi : Function.Surjective
      (fun v : primalLevi x => v⁻¹*leviRestriction (primalLevi x) (frob^f) hFstable v))
    (hLangRoot : ∀ k, 0<k → Function.Surjective (fun v : G => v⁻¹*(frob^k) v))
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (symplecticGroup K rankN → cyclotomicClosure)) (rankSign : ℕ)
    (hSigned : ∀ eta : Irr (symplecticGroup K rankN), eta∈globalSeries s →
      ∃! beta : Irr M, beta∈rationalSeries s ∧
        ∀ g, eta g=((-1 : cyclotomicClosure)^rankSign * R beta.closureValue g : ℂ))
    (hGalois : ∀ beta : Irr M, beta∈rationalSeries s →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (g : symplecticGroup K rankN),
        R (fun m => tau (beta.closureValue m)) g=tau (R beta.closureValue g))
    (hDLCovariance : ∀ z : MulAction.stabilizer (MulAut (symplecticGroup K rankN)) x,
      (∀ eta, eta∈rationalSeries s ↔ Irr.automorphism (lower z) eta∈rationalSeries s) →
      ∀ beta : Irr M, beta∈rationalSeries s → ∀ g : symplecticGroup K rankN,
        R (Irr.automorphism (lower z) beta).closureValue g=
          R beta.closureValue (z.val.symm g))
    (hRestriction : ∀ (z : MulAction.stabilizer (MulAut (symplecticGroup K rankN)) x) (m : M),
      (lower z m : symplecticGroup K rankN)=z.val m)
    (n0 t : ℕ) (blockSize : Fin (t+1) → ℕ)
    (hblockPositive : ∀ j, 0 < blockSize j)
    (hrank : rankN = n0 + ∑ j, blockSize j)
    (hOrderAmbient : (Nat.card (symplecticGroup K rankN)).factorization 2 = f * rankN^2)
    (hOrderLevi : (Nat.card M).factorization 2 =
      f * (n0^2 + ∑ j, Nat.choose (blockSize j) 2))
    (k Kmodel : Type) [Field k] [IsAlgClosed k] [Field Kmodel] [Fintype Kmodel]
    [Algebra Kmodel k]
    (GA H : Grp (Over (Spec (CommRingCat.of k))))
    (iota : H ⟶ GA) [Mono iota.hom.hom]
    (Phi : End GA) (pointEquiv : G ≃* (base k ⟶ GA.X))
    (hPointFrob : ∀ g : G, pointEquiv (frob g) = pointEnd k Phi (pointEquiv g))
    (FH : End H) (hFHsquare : FH ≫ iota = iota ≫ Phi^f)
    (hDomainPhi : FiniteModelSteinbergR11.Domain Kmodel k GA Phi)
    (hDomainFH : FiniteModelSteinbergR11.Domain Kmodel k H FH)
    (eFixed : symplecticGroup K rankN ≃* fixedPoints k (Phi^f))
    (heFixed : ∀ v, (eFixed v).val = pointEquiv (e v))
    (eLevi : M ≃* fixedPoints k FH)
    (heLevi : ∀ m : M, pointMap k iota (eLevi m).val = pointEquiv (e (m : symplecticGroup K rankN)))
    (hSchemeRestriction : ∀ (j : ℕ) (z : symplecticGroup K rankN), 0<j →
      (MulAut.conj z * fieldGenerator K rankN^j) • x = x →
      ∃ tau : End H,
        tau ≫ iota = iota ≫ (innerEnd k GA (pointEquiv (e z)) * Phi^j))

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V8_CALLER_INPUTS"
    (← IO.getStderr).flush

local notation "normalizedW" => original_character_witness
  (K := K) (n := rankN) (f := f) (hn := hn)
  (hf := hf) (hcard := hcard) (hFieldOrder := hFieldOrder) (hAut := hAut)
  (hOuter := hOuter) (G := G) (X := X) (T := T)
  (D := D) (Q := Q) (Qstar := Qstar) (x := x)
  (M := M) (lower := lower) (dualLevi := dualLevi) (i := i)
  (s := s) (hs := hs) (hcentral := hcentral) (globalSeries := globalSeries)
  (rationalSeries := rationalSeries) (phiStar := phiStar) (chi := chi) (hchi := hchi)
  (hfieldCovariance := hfieldCovariance) (hpartition := hpartition) (hdual := hdual) (hclasses := hclasses)
  (dualAction := dualAction) (hdualNormalizer := hdualNormalizer) (hglobalCovariance := hglobalCovariance) (hcovariance := hcovariance)
  (Fstar := Fstar) (hrational := hrational) (q := q) (hq := hq)
  (qstar := qstar) (duality := duality) (hrepresentative := hrepresentative) (hqker := hqker)
  (hqstar := hqstar) (hqstarKer := hqstarKer) (hLeviInner := hLeviInner) (hLowerInner := hLowerInner)
  (hnonempty := hnonempty) (hLowerPartition := hLowerPartition) (frob := frob) (e := e)
  (he := he) (hfixed := hfixed) (hphi := hphi) (primalLevi := primalLevi)
  (hLevi := hLevi) (hLeviAction := hLeviAction) (hFstable := hFstable) (hLangLevi := hLangLevi)
  (hLangRoot := hLangRoot) (R := R) (rankSign := rankSign) (hSigned := hSigned)
  (hGalois := hGalois) (hDLCovariance := hDLCovariance) (hRestriction := hRestriction) (n0 := n0)
  (t := t) (blockSize := blockSize) (hblockPositive := hblockPositive) (hrank := hrank)
  (hOrderAmbient := hOrderAmbient) (hOrderLevi := hOrderLevi) (k := k) (Kmodel := Kmodel)
  (GA := GA) (H := H) (iota := iota) (Phi := Phi)
  (pointEquiv := pointEquiv) (hPointFrob := hPointFrob) (FH := FH) (hFHsquare := hFHsquare)
  (hDomainPhi := hDomainPhi) (hDomainFH := hDomainFH) (eFixed := eFixed) (heFixed := heFixed)
  (eLevi := eLevi) (heLevi := heLevi) (hSchemeRestriction := hSchemeRestriction)
local notation "originalEta" => pointEquiv.toMonoidHom.comp e
local notation "originalEtaFixed" => original_point_fixed Phi f pointEquiv e eFixed heFixed
local notation "normalizedBeta" => pullbackIrr
  (MulEquiv.symm (MulEquiv.subgroupMap (MulAut.conj ((retainedWitnessU normalizedW)⁻¹)) M))
  (retainedWitnessBeta normalizedW)
local notation "normalizedLower" => MulAut.congr
  (MulEquiv.subgroupMap (MulAut.conj ((retainedWitnessU normalizedW)⁻¹)) M)
  (retainedWitnessB normalizedW)

variable {U J : Grp (Over (Spec (CommRingCat.of k)))}
variable (iU : U ⟶ GA) (j : J ⟶ GA)
variable (step : U ⟶ J) (hstep : iU ≫ (Phi ^ f) = step ≫ j)
variable (sU0 : M → Aut U)
variable (hsU0 : ∀ m : M, Normalizes k (i := iU) (originalEta (m : (symplecticGroup K rankN))) (sU0 m).hom)
variable (hi0 : IsClosedImmersion iU.hom.hom.left)
variable (hj0 : IsClosedImmersion j.hom.hom.left)
local notation "ip" => conjugatedInclusion k iU ((originalEta ((retainedWitnessU normalizedW)))⁻¹)
local notation "jp" => conjugatedInclusion k j ((originalEta ((retainedWitnessU normalizedW)))⁻¹)
local notation "MP" => M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))
local notation "eM" => MulEquiv.subgroupMap (MulAut.conj ((retainedWitnessU normalizedW))⁻¹) M
variable (hi : IsClosedImmersion (conjugatedInclusion k iU ((originalEta ((retainedWitnessU normalizedW)))⁻¹)).hom.hom.left)
variable (hj : IsClosedImmersion (conjugatedInclusion k j ((originalEta ((retainedWitnessU normalizedW)))⁻¹)).hom.hom.left)
variable (hft : LocallyOfFiniteType GA.X.hom) (hqc : QuasiCompact GA.X.hom)
variable (haff : IsAffine GA.X.left) (hred : IsReduced GA.X.left)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
variable (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
variable (Q0 : QuotientData k GA U iU) (T0 : QuotientData k GA J j)
variable (Qnorm : QuotientData k GA U (conjugatedInclusion k iU ((originalEta ((retainedWitnessU normalizedW)))⁻¹))) (Tnorm : QuotientData k GA J (conjugatedInclusion k j ((originalEta ((retainedWitnessU normalizedW)))⁻¹)))
variable (hImage0 : (iU ≫ (Phi ^ f)).hom.hom.left.ker = j.hom.hom.left.ker)
variable (hImage : ((conjugatedInclusion k iU ((originalEta ((retainedWitnessU normalizedW)))⁻¹)) ≫ (Phi ^ f)).hom.hom.left.ker = (conjugatedInclusion k j ((originalEta ((retainedWitnessU normalizedW)))⁻¹)).hom.hom.left.ker)
local notation "hF" => EvenSymplecticNormalizedOrdinaryGeometryR66.normalized_step
  k originalEta ((retainedWitnessU normalizedW)) iU j (Phi ^ f) step hstep originalEtaFixed
local notation "bM" => MonoidHom.comp originalEta (Subgroup.subtype MP)
local notation "cBase" => (fun m : MP => sU0 (MulEquiv.symm eM m))
local notation "hcBase" => EvenSymplecticNormalizedOrdinaryGeometryR66.lower_normalizes
  k originalEta M ((retainedWitnessU normalizedW)) iU sU0 hsU0
local notation "c0" => EvenSymplecticNormalizedOrdinaryGeometryR66.imageAction
  k originalEta M ((retainedWitnessU normalizedW)) iU j (Phi ^ f) sU0 hsU0 hj hImage
local notation "hc0" => EvenSymplecticNormalizedOrdinaryGeometryR66.image_normalizes
  k originalEta M ((retainedWitnessU normalizedW)) iU j (Phi ^ f) originalEtaFixed sU0 hsU0 hj hImage
local notation "Xordinary" => EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryGeometry
  k originalEta ((retainedWitnessU normalizedW)) iU j (Phi ^ f) step hstep originalEtaFixed hi hj hft hqc haff hred hQuotient hOrbit Qnorm Tnorm
local notation "Aordinary" => EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction
  k originalEta M ((retainedWitnessU normalizedW)) iU j (Phi ^ f) step hstep originalEtaFixed sU0 hsU0 hi hj hft hqc haff hred hQuotient hOrbit Qnorm Tnorm hImage

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V8_ORDINARY_CONTEXT"
    (← IO.getStderr).flush

/- Actual positive images of the SAME normalized radical; zero is definitionally U/ip/Qnorm. -/
variable (rGeom : ℕ)
variable (hPositiveReturn : ((Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) ^ (rGeom + 1) : End GA) = (Phi ^ f))
variable (Htail : Fin rGeom → Grp (Over (Spec (CommRingCat.of k))))
variable (iTail : ∀ t, Htail t ⟶ GA)
variable (hTailClosed : ∀ t, IsClosedImmersion (iTail t).hom.hom.left)
variable (hTailImage : ∀ t,
  ((conjugatedInclusion k iU ((originalEta ((retainedWitnessU normalizedW)))⁻¹)) ≫ ((Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) ^ (t.val + 1) : End GA)).hom.hom.left.ker = (iTail t).hom.hom.left.ker)
variable (hUft : LocallyOfFiniteType U.X.hom) (hUqc : QuasiCompact U.X.hom)
variable (hJft : LocallyOfFiniteType J.X.hom) (hJqc : QuasiCompact J.X.hom)
variable (hTailFT : ∀ t, LocallyOfFiniteType (Htail t).X.hom)
variable (hTailQC : ∀ t, QuasiCompact (Htail t).X.hom)
variable (Qtail : ∀ t, QuotientData k GA (Htail t) (iTail t))
local notation "VH" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)
local notation "vi" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => VH t ⟶ GA) ip iTail t)
local notation "vhi" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) =>
    IsClosedImmersion (Over.Hom.left (Mon.Hom.hom (InducedCategory.Hom.hom (vi t))))) hi hTailClosed t)
local notation "vQ" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) =>
    QuotientData k GA (VH t) (vi t)) Qnorm Qtail t)
local notation "vft" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) =>
    LocallyOfFiniteType (Over.hom (Grp.X (VH t)))) hUft hTailFT t)
local notation "vqc" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) =>
    QuasiCompact (Over.hom (Grp.X (VH t)))) hUqc hTailQC t)
variable (ss : ∀ t : Fin rGeom, ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t.castSucc ⟶ ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t.succ)
variable (s0 : ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) (Fin.last rGeom) ⟶ J)
variable (hss : ∀ t : Fin rGeom, ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ GA) (conjugatedInclusion k iU ((originalEta ((retainedWitnessU normalizedW)))⁻¹)) iTail t)) t.castSucc ≫ (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) = ss t ≫ ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ GA) (conjugatedInclusion k iU ((originalEta ((retainedWitnessU normalizedW)))⁻¹)) iTail t)) t.succ)
variable (hs0 : ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ GA) (conjugatedInclusion k iU ((originalEta ((retainedWitnessU normalizedW)))⁻¹)) iTail t)) (Fin.last rGeom) ≫ (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) = s0 ≫ (conjugatedInclusion k j ((originalEta ((retainedWitnessU normalizedW)))⁻¹)))

local notation "ct" => retainedTailAction k originalEta M ((retainedWitnessU normalizedW)) iU sU0 hsU0 rGeom (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) Htail iTail hTailClosed hTailImage
local notation "cH" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => MP → Aut (VH t))
    cBase (fun q m => ct q m) t)

local notation "hcH" => retainedImageFamilyNormalizes k originalEta M ((retainedWitnessU normalizedW)) iU sU0 hsU0 rGeom (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi)))
  Htail iTail hTailClosed hTailImage
local notation "VG" => (fun _ : Fin (rGeom + 1) => GA)
local notation "VJ" => HomogeneousQuotientSkewWordR8.targetGroup k rGeom VH J
local notation "vj" => HomogeneousQuotientSkewWordR8.targetInclusion k rGeom GA VH J vi jp
local notation "VGprod" => (∏ᶜ VG)
local notation "vIncl" => HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) VG VH vi
local notation "vJIncl" => HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) VG VJ vj
local notation "vSkew" => HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (rGeom + 1)) VG VG
  (HomogeneousQuotientSkewWordR8.predecessor rGeom)
  (HomogeneousQuotientSkewWordR8.ambientStep k rGeom GA (Iso.refl GA) (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))))
local notation "vStep" => HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (rGeom + 1)) VH VJ
  (HomogeneousQuotientSkewWordR8.predecessor rGeom)
  (HomogeneousQuotientSkewWordR8.subgroupStep k rGeom VH J s0 ss)

local notation "vh0" => retainedTerminalSquare k originalEta ((retainedWitnessU normalizedW)) iU j rGeom (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) Htail iTail s0 hs0
local notation "vSquare" => HomogeneousQuotientProductNaturalityR8.inclusion_square k (Fin (rGeom + 1))
  VG VH VG VJ vi vj (HomogeneousQuotientSkewWordR8.predecessor rGeom)
  (HomogeneousQuotientSkewWordR8.ambientStep k rGeom GA (Iso.refl GA) (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))))
  (HomogeneousQuotientSkewWordR8.subgroupStep k rGeom VH J s0 ss)
  (HomogeneousQuotientSkewWordR8.step_square k rGeom GA VH J vi jp (Iso.refl GA)
    (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) s0 ss vh0 hss)
variable (vClosed : IsClosedImmersion (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) ((fun _ : Fin (rGeom + 1) => GA)) ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ GA) (conjugatedInclusion k iU ((originalEta ((retainedWitnessU normalizedW)))⁻¹)) iTail t))).hom.hom.left)
variable (vJClosed : IsClosedImmersion (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) ((fun _ : Fin (rGeom + 1) => GA)) (HomogeneousQuotientSkewWordR8.targetGroup k rGeom ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J) (HomogeneousQuotientSkewWordR8.targetInclusion k rGeom GA ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ GA) (conjugatedInclusion k iU ((originalEta ((retainedWitnessU normalizedW)))⁻¹)) iTail t)) (conjugatedInclusion k j ((originalEta ((retainedWitnessU normalizedW)))⁻¹)))).hom.hom.left)
variable (vAmbientFT : LocallyOfFiniteType ((∏ᶜ ((fun _ : Fin (rGeom + 1) => GA)))).X.hom)
variable (vAmbientQC : QuasiCompact ((∏ᶜ ((fun _ : Fin (rGeom + 1) => GA)))).X.hom)
variable (vAmbientAff : IsAffine ((∏ᶜ ((fun _ : Fin (rGeom + 1) => GA)))).X.left) (vAmbientRed : IsReduced ((∏ᶜ ((fun _ : Fin (rGeom + 1) => GA)))).X.left)
variable (QG : QuotientData k ((∏ᶜ ((fun _ : Fin (rGeom + 1) => GA)))) (∏ᶜ ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t))) (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) ((fun _ : Fin (rGeom + 1) => GA)) ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ GA) (conjugatedInclusion k iU ((originalEta ((retainedWitnessU normalizedW)))⁻¹)) iTail t))))
variable (RG : QuotientData k ((∏ᶜ ((fun _ : Fin (rGeom + 1) => GA)))) (∏ᶜ (HomogeneousQuotientSkewWordR8.targetGroup k rGeom ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J)) (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) ((fun _ : Fin (rGeom + 1) => GA)) (HomogeneousQuotientSkewWordR8.targetGroup k rGeom ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J) (HomogeneousQuotientSkewWordR8.targetInclusion k rGeom GA ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ GA) (conjugatedInclusion k iU ((originalEta ((retainedWitnessU normalizedW)))⁻¹)) iTail t)) (conjugatedInclusion k j ((originalEta ((retainedWitnessU normalizedW)))⁻¹)))))
local notation "VP" => intersectionQuotient k vIncl vJIncl vClosed vJClosed
  vAmbientFT vAmbientQC vAmbientAff hQuotient
variable (Sprod : intersectionProductQuotient k (Fin (rGeom + 1)) VG VH VJ vi vj)
variable (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
local notation "vo" => HomogeneousQuotientIntersectionMapR8.orbit k vIncl vJIncl QG RG VP
local notation "vho" => HomogeneousQuotientIntersectionMapR8.orbit_square k vIncl vJIncl QG RG VP
local notation "vcan" => canonicalOrbit k vIncl vJIncl vClosed vJClosed
  vAmbientFT vAmbientQC vAmbientAff hQuotient QG RG
local notation "vhcan" => canonicalOrbit_square k vIncl vJIncl vClosed vJClosed
  vAmbientFT vAmbientQC vAmbientAff hQuotient QG RG
local notation "Yvary" => HomogeneousLangGeometryR8.geometry k vIncl vJIncl vClosed vJClosed
  vAmbientFT vAmbientQC vAmbientAff vAmbientRed hQuotient hOrbit QG RG vSkew vStep vSquare
local notation "va" => MonoidHom.comp (HomogeneousSkewLangTranslationR8.pointTuple k rGeom GA (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi)))) originalEta
local notation "vb" => MonoidHom.comp (HomogeneousSkewLangTranslationR8.pointTuple k rGeom GA (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi)))) bM
local notation "vcJ" => HomogeneousSkewLangTranslationR8.targetRestriction k rGeom VH J cH c0
local notation "vs" => HomogeneousLangProductTranslationDataR8.sourceRestriction k (Fin (rGeom + 1)) VH cH
local notation "vt" => HomogeneousLangProductTranslationDataR8.targetRestriction k (Fin (rGeom + 1)) VJ vcJ
local notation "vch" => HomogeneousSkewLangTranslationR8.component_normalizes k rGeom GA VH vi (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) bM cH hcH
local notation "vcj" => HomogeneousSkewLangTranslationR8.target_normalizes k rGeom GA VH J vi jp (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) bM cH c0 hcH hc0
local notation "vhs" => HomogeneousLangProductTranslationDataR8.source_normalizes
  k (Fin (rGeom + 1)) VG VH vi vb cH vch
local notation "vht" => HomogeneousLangProductTranslationDataR8.target_normalizes
  k (Fin (rGeom + 1)) VG VJ vj vb vcJ vcj

local notation "vreturn" => retainedPositiveReturn (k := k) (Phi ^ f) rGeom (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) hPositiveReturn
local notation "vha" => (fun n => HomogeneousSkewLangTranslationR8.pointTuple_fixed
  k rGeom GA (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (Iso.refl GA) (Phi ^ f) vreturn (originalEta n) (originalEtaFixed n))
local notation "vhb" => (fun m : MP => HomogeneousSkewLangTranslationR8.pointTuple_fixed
  k rGeom GA (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (Iso.refl GA) (Phi ^ f) vreturn (bM m) (originalEtaFixed (m : (symplecticGroup K rankN))))
local notation "Avary" => HomogeneousLangTranslationActionR8.action k vIncl vJIncl QG RG VP
  vcan vhcan vSkew vStep vSquare va vb vs vt vhs vht vha vhb
local notation "Araw" => HomogeneousSkewLangTranslationR8.productAction k rGeom GA VH J vi jp
  (Iso.refl GA) (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) s0 ss vh0 hss (Phi ^ f) vreturn QG RG VP originalEta bM originalEtaFixed
  (fun m : MP => originalEtaFixed (m : (symplecticGroup K rankN))) cH c0 hcH hc0
local notation "ArawOrdinary" => HomogeneousSkewLangTranslationR8.originalAction k rGeom GA VH J vi jp
  vhi hj hft hqc haff hQuotient vQ Tnorm (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (Phi ^ f) step hF originalEta bM originalEtaFixed
  (fun m : MP => originalEtaFixed (m : (symplecticGroup K rankN))) cH c0 hcH hc0
local notation "rawReduction" => HomogeneousSkewLangProductR8.reductionIso k rGeom GA VH J vi jp
  vhi hj hft hqc haff vft vqc hJft hJqc hQuotient vQ Tnorm (Iso.refl GA) (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi)))
  s0 ss vh0 hss (Phi ^ f) step hF vreturn QG RG VP Sprod hProduct

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V8_VARYING_CONTEXT"
    (← IO.getStderr).flush

/- Literal original constant construction, with its canonical finite coordinates. -/
local notation "selected" => (fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))
local notation "NC" => normal selected
local notation "BC" => CyclicLiftQuotientR14.carrier selected MP 1
local notation "MC" => Subgroup.subgroupOf NC BC
local notation "cb" => CyclicLiftQuotientR14.generator selected MP 1
local notation "eLower" => retainedCyclicLowerEquiv selected MP ((retainedWitnessStable normalizedW))
local notation "finiteAction" => SkewLeviFiberProduct.action NC BC
variable (Kaction : (Subgroup.subgroupOf (normal ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi)))) (CyclicLiftQuotientR14.carrier ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))) 1)) →* Aut GA) (sU : (Subgroup.subgroupOf (normal ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi)))) (CyclicLiftQuotientR14.carrier ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))) 1)) → Aut U)
variable (hsU : ∀ m, (conjugatedInclusion k iU ((originalEta ((retainedWitnessU normalizedW)))⁻¹)) ≫ (Kaction m).hom = (sU m).hom ≫ (conjugatedInclusion k iU ((originalEta ((retainedWitnessU normalizedW)))⁻¹)))
variable (horder : orderOf (QuotientGroup.mk' (Subgroup.subgroupOf (normal ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi)))) (CyclicLiftQuotientR14.carrier ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))) 1)) (CyclicLiftQuotientR14.generator ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))) 1)) = rGeom + 1)
variable (hgen : Subgroup.zpowers (QuotientGroup.mk' (Subgroup.subgroupOf (normal ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi)))) (CyclicLiftQuotientR14.carrier ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))) 1)) (CyclicLiftQuotientR14.generator ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))) 1)) = ⊤)
variable (hpsi : ∀ m, (Kaction m).hom ≫ (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) =
  (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) ≫ (Kaction (conjugationAction (Subgroup.subgroupOf (normal ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi)))) (CyclicLiftQuotientR14.carrier ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))) 1)) (CyclicLiftQuotientR14.generator ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))) 1) m)).hom)
run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V12_AFTER_CYCLIC_CONTEXT"
    (← IO.getStderr).flush

local notation "CPG" => CyclicEndomorphismFixedR8.product GA (rGeom + 1)
local notation "CPU" => CyclicEndomorphismFixedR8.product U (rGeom + 1)
local notation "ci" => SkewEndomorphismNaturalityR8.productMap ip (rGeom + 1)
local notation "cPhi" => skewEnd GA (Kaction (powerElement MC cb)) (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (rGeom + 1)
variable {JC : Grp (Over (Spec (CommRingCat.of k)))} (cj : JC ⟶ (CyclicEndomorphismFixedR8.product GA (rGeom + 1)))
run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V14_BEFORE_CLOSED"
    (← IO.getStderr).flush

variable (chiClosed : constantProductClosed k GA U ip (rGeom + 1))
run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V14_AFTER_CLOSED"
    (← IO.getStderr).flush

variable [chjClosed : IsClosedImmersion cj.hom.hom.left]
variable (cft : LocallyOfFiniteType (CyclicEndomorphismFixedR8.product GA (rGeom + 1)).X.hom) (cqc : QuasiCompact (CyclicEndomorphismFixedR8.product GA (rGeom + 1)).X.hom)
variable (caff : IsAffine (CyclicEndomorphismFixedR8.product GA (rGeom + 1)).X.left) (cred : IsReduced (CyclicEndomorphismFixedR8.product GA (rGeom + 1)).X.left)
run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V14_BEFORE_CQ"
    (← IO.getStderr).flush

variable (CQ : constantProductQuotient k GA U ip (rGeom + 1))
run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V14_AFTER_CQ"
    (← IO.getStderr).flush

variable (CT : constantTargetQuotient k GA JC (rGeom + 1) cj)
run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V12_AFTER_CONSTANT_QUOTIENTS"
    (← IO.getStderr).flush

variable (cstep : (CyclicEndomorphismFixedR8.product U (rGeom + 1)) ⟶ JC) (hcstep : (SkewEndomorphismNaturalityR8.productMap (conjugatedInclusion k iU ((originalEta ((retainedWitnessU normalizedW)))⁻¹)) (rGeom + 1)) ≫ (skewEnd GA (Kaction (powerElement (Subgroup.subgroupOf (normal ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi)))) (CyclicLiftQuotientR14.carrier ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))) 1)) (CyclicLiftQuotientR14.generator ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))) 1))) (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (rGeom + 1)) = cstep ≫ cj)
variable (hcImage : ((SkewEndomorphismNaturalityR8.productMap (conjugatedInclusion k iU ((originalEta ((retainedWitnessU normalizedW)))⁻¹)) (rGeom + 1)) ≫ (skewEnd GA (Kaction (powerElement (Subgroup.subgroupOf (normal ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi)))) (CyclicLiftQuotientR14.carrier ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))) 1)) (CyclicLiftQuotientR14.generator ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))) 1))) (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (rGeom + 1))).hom.hom.left.ker = cj.hom.hom.left.ker)
run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V12_AFTER_CONSTANT_IMAGE"
    (← IO.getStderr).flush

local notation "CW" => intersectionQuotient k ci cj chiClosed chjClosed cft cqc caff hQuotient
local notation "Co" => canonicalOrbit k ci cj chiClosed chjClosed cft cqc caff hQuotient CQ CT
local notation "Cho" => canonicalOrbit_square k ci cj chiClosed chjClosed cft cqc caff hQuotient CQ CT
local notation "Xconstant" => HomogeneousLangGeometryR8.geometry k ci cj chiClosed chjClosed
  cft cqc caff cred hQuotient hOrbit CQ CT cPhi cstep hcstep
local notation "etaN" => MonoidHom.comp originalEta (MulEquiv.toMonoidHom (MulEquiv.symm (normalEquiv selected)))
variable (hcPower : ((Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) ^ (rGeom + 1) : End GA) = (Phi ^ f) ≫ (Kaction (powerElement (Subgroup.subgroupOf (normal ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi)))) (CyclicLiftQuotientR14.carrier ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))) 1)) (CyclicLiftQuotientR14.generator ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))) 1))).hom)
variable (hcK : ∀ (m : (Subgroup.subgroupOf (normal ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi)))) (CyclicLiftQuotientR14.carrier ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))) 1))) n, (MonoidHom.comp originalEta (MulEquiv.toMonoidHom (MulEquiv.symm (normalEquiv ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))))))) n ≫ (Kaction m).hom.hom.hom = (MonoidHom.comp originalEta (MulEquiv.toMonoidHom (MulEquiv.symm (normalEquiv ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))))))) ((SkewLeviFiberProduct.action (normal ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi)))) (CyclicLiftQuotientR14.carrier ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))) 1)) m n))
variable (hcb : ∀ n, (MonoidHom.comp originalEta (MulEquiv.toMonoidHom (MulEquiv.symm (normalEquiv ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))))))) n ≫ (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))).hom.hom = (MonoidHom.comp originalEta (MulEquiv.toMonoidHom (MulEquiv.symm (normalEquiv ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))))))) ((SkewLeviFiberProduct.action (normal ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi)))) (CyclicLiftQuotientR14.carrier ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))) 1)) (CyclicLiftQuotientR14.generator ((fieldGenerator K rankN) ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj ((retainedWitnessU normalizedW))⁻¹))) 1) n))
run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V12_AFTER_CONSTANT_COVARIANCE"
    (← IO.getStderr).flush

local notation "cEtaTuple" => HomogeneousSkewOriginalPointCovarianceR8.tuple k rGeom GA (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) etaN
local notation "ca" => ambientAction GA MC cb Kaction rGeom horder hgen
local notation "cu" => radicalRestriction ip MC cb Kaction sU hsU rGeom horder hgen
local notation "hcu" => radical_square ip MC cb Kaction sU hsU rGeom horder hgen
local notation "hcF" => ambient_commutes GA MC cb Kaction rGeom horder hgen (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) hpsi
local notation "cJAction" => HomogeneousLangImageActionR8.targetRestriction k ci cj cPhi hcImage ca cu hcu hcF
local notation "hcJAction" => HomogeneousLangImageActionR8.target_square k ci cj cPhi hcImage ca cu hcu hcF
local notation "hcov" => HomogeneousSkewOriginalPointCovarianceR8.covariance
  k rGeom GA (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) etaN finiteAction MC cb Kaction horder hgen hcK hcb
local notation "cEtaFixed" => (fun n : NC => originalEtaFixed (MulEquiv.symm (normalEquiv selected) n))
local notation "htF" => HomogeneousSkewOriginalSemidirectR8.tuple_fixed
  k MC cb Kaction rGeom (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi))) etaN (Phi ^ f) cEtaFixed hcPower
local notation "Aconstant" => HomogeneousLangFiberProductActionR8.action
  k ci cj CQ CT CW Co Cho cPhi cstep hcstep NC BC cEtaTuple ca cu cJAction hcu hcJAction hcov htF hcF
local notation "normalProductActual" => MonoidHom.comp (VirtualDiagonalCentralizer.normalProductInclusion NC BC)
  (MulEquiv.toMonoidHom (MulEquiv.prodCongr (normalEquiv selected) eLower))

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V8_BEFORE_PUBLIC_HEADER"
    (← IO.getStderr).flush

include K rankN f hn hf hcard hFieldOrder hAut hOuter G X T D Q Qstar x M lower dualLevi i s hs hcentral globalSeries rationalSeries phiStar chi hchi hfieldCovariance hpartition hdual hclasses dualAction hdualNormalizer hglobalCovariance hcovariance Fstar hrational q hq qstar duality hrepresentative hqker hqstar hqstarKer hLeviInner hLowerInner hnonempty hLowerPartition frob e he hfixed hphi primalLevi hLevi hLeviAction hFstable hLangLevi hLangRoot R rankSign hSigned hGalois hDLCovariance hRestriction n0 t blockSize hblockPositive hrank hOrderAmbient hOrderLevi k Kmodel GA H iota Phi pointEquiv hPointFrob FH hFHsquare hDomainPhi hDomainFH eFixed heFixed eLevi heLevi hSchemeRestriction in
include hi Qnorm Tnorm Qtail hUft hUqc hJft hJqc hTailFT hTailQC Sprod hProduct in
/-- Original even-symplectic chosen-character conclusion. One original
normalization fixes u and beta; all geometric inputs below use that SAME
certificate, and the matched pair retains its exact lower character. -/
theorem original_given_matched [CharP k 2]
    (C : PublishedCompactSupport k 2) (hSupport : SupportInput C)
    (hIso : IsomorphismTransportInput C) (ell : CoefficientPrime 2)
    (dBDR : ℕ)
    (hDL : ∀ theta ∈ (rationalSeries s),
      FiniteBimoduleContractionR8.contract
        (eulerTrace C
          (HomogeneousLangGeometryR8.geometry k iU j hi0 hj0 hft hqc haff hred
            hQuotient hOrbit Q0 T0 (Phi ^ f) step hstep) ell
          (HomogeneousLangTranslationActionR8.action k iU j Q0 T0
            (intersectionQuotient k iU j hi0 hj0 hft hqc haff hQuotient)
            (canonicalOrbit k iU j hi0 hj0 hft hqc haff hQuotient Q0 T0)
            (canonicalOrbit_square k iU j hi0 hj0 hft hqc haff hQuotient Q0 T0)
            (Phi ^ f) step hstep originalEta (originalEta.comp M.subtype) sU0
            (by
              letI := hj0
              exact fun m => GroupSchemeImageNormalizerR8.action k iU j (Phi ^ f) hImage0 (originalEta.comp M.subtype) sU0 hsU0 m)
            hsU0 (by
              intro m
              letI := hj0
              have ht := GroupSchemeImageNormalizerR8.normalizes k iU j (Phi ^ f) hImage0
                (originalEta.comp M.subtype) sU0 hsU0 m
              have hfix : (originalEta.comp M.subtype) m ≫ (Phi ^ f).hom.hom =
                  (originalEta.comp M.subtype) m := originalEtaFixed (M.subtype m)
              rw [hfix] at ht
              exact ht)
            originalEtaFixed (fun m => originalEtaFixed (m : (symplecticGroup K rankN))))) theta =
          fun n => (R theta.closureValue n : ℂ))
    (hBDR : ∀ thetaPrime : Irr MP,
      thetaPrime ∈ (pullbackIrr (eM).symm) '' (rationalSeries s) →
      FiniteBimoduleContractionR8.contract
        (fun x => eulerTrace C Xconstant ell Aconstant (normalProductActual x)) thetaPrime =
          fun n => (-1 : ℂ)^dBDR *
            FiniteBimoduleContractionR8.contract (eulerTrace C Yvary ell Avary) thetaPrime n)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition (fieldGenerator K rankN) f)
    (hInt : IntegerTraceInput C)
    (hBrauer : ∀ (B : Type) [Group B] [Finite B], BrauerRealisationInput B) :
    ∃ P0 : CyclotomicMatchedPairData NC BC
      (chi.realization.pullbackOfEquiv (normalEquiv selected).symm) (conjugationImage NC),
      P0.alpha = (pullbackIrr (eLower).symm normalizedBeta).realization.pullbackOfEquiv
        (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv NC BC).symm ∧
      P0.alpha.field = normalizedBeta.field ∧
      Nonempty (CyclotomicMatchedPairRealization (symplecticGroup K rankN)
        chi.realization (characterStabilizer chi)) := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_TYPEC_CHOSEN_V4_PUBLIC_ENTRY"
      (← IO.getStderr).flush
  exact matched_from_original_geometry
    (k := k) (G := GA) (U := U)
    (J := J) (S := (symplecticGroup K rankN)) (eta := originalEta)
    (M := M) (u := ((retainedWitnessU normalizedW))) (i := iU)
    (j := j) (F := (Phi ^ f)) (step := step)
    (hstep := hstep) (hEtaF := originalEtaFixed) (s := sU0)
    (hs := hsU0) (hi0 := hi0) (hj0 := hj0)
    (hi := hi) (hj := hj) (hft := hft)
    (hqc := hqc) (haff := haff) (hred := hred)
    (hQuotient := hQuotient) (hOrbit := hOrbit) (Q0 := Q0)
    (T0 := T0) (Q := Qnorm) (T := Tnorm)
    (hImage0 := hImage0) (hImage := hImage) (rGeom := rGeom)
    (psiScheme := (Phi ^ (orderOf (fieldGenerator K rankN) / Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K rankN) chi)))) (hPositiveReturn := hPositiveReturn) (Htail := Htail)
    (iTail := iTail) (hTailClosed := hTailClosed) (hTailImage := hTailImage)
    (hUft := hUft) (hUqc := hUqc) (hJft := hJft)
    (hJqc := hJqc) (hTailFT := hTailFT) (hTailQC := hTailQC)
    (Qtail := Qtail) (ss := ss) (s0 := s0)
    (hss := hss) (hs0 := hs0) (vClosed := vClosed)
    (vJClosed := vJClosed) (vAmbientFT := vAmbientFT) (vAmbientQC := vAmbientQC)
    (vAmbientAff := vAmbientAff) (vAmbientRed := vAmbientRed) (QG := QG)
    (RG := RG) (Sprod := Sprod) (hProduct := hProduct)
    (phi := (fieldGenerator K rankN)) (chi := chi) (hMP := ((retainedWitnessStable normalizedW)))
    (K := Kaction) (sU := sU) (hsU := hsU)
    (horder := horder) (hgen := hgen) (hpsi := hpsi)
    (JC := JC) (cj := cj) (chiClosed := chiClosed)
    (chjClosed := chjClosed) (cft := cft) (cqc := cqc)
    (caff := caff) (cred := cred) (CQ := CQ)
    (CT := CT) (cstep := cstep) (hcstep := hcstep)
    (hcImage := hcImage) (hcPower := hcPower) (hcK := hcK)
    (hcb := hcb) (C := C) (hSupport := hSupport)
    (hIso := hIso) (ell := ell) (R := R)
    (series := (rationalSeries s)) (dBDR := dBDR) (hDL := hDL)
    (hBDR := hBDR) (fieldDegree := f) (recognition := recognition)
    (hInt := hInt) (hBrauer := hBrauer) (rankSign := rankSign)
    (bPrime := normalizedLower) (hbPrime := (retainedWitnessLowerSelected normalizedW)) (betaPrime := normalizedBeta)
    (hbetaMem := ⟨(retainedWitnessBeta normalizedW), (retainedWitnessOriginalMembership normalizedW), rfl⟩) (derivedFixed := (retainedWitnessBetaFixed normalizedW)) (derivedOrder := (retainedWitnessStrictOrder normalizedW))
    (derivedField := (retainedWitnessBetaField normalizedW)) (derivedSigned := (retainedWitnessSigned normalizedW))

end OriginalCaller

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V4_AFTER_PUBLIC_DECLARATION"
    (← IO.getStderr).flush

end Feit.EvenSymplecticNormalizedMatchedR67
