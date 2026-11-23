import Feit.EvenSymplecticNormalizedOrdinaryQuotientsR69
import Feit.GroupSchemeFiniteProductGeometryR8
import Feit.HomogeneousQuotientFiniteProductIsoR8

/-! The actual constant product quotient at the SAME original normalization.
One returned OQ pair is chosen once; every factor uses its first quotient.
The literal product inclusion and its affine finite-type geometry are derived,
and the registered finite-product statement is applied only to its canonical
comparison. Original radical/image/model applicability and later reducedness,
varying geometry and BDR/DL work remain explicit original obligations. -/
noncomputable section
set_option Elab.async false

namespace Feit.EvenSymplecticNormalizedConstantQuotientR69
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj BigOperators
open CyclicAutomorphismAmbient AlgebraicSchemeActionR8
open EvenSymplecticNonidentityGeneratorR66
open E6O7AlgebraicSeriesPairR45 EvenDOriginalPairLiftR50
open EvenDOriginalCharacterRootR50 SelectorStabilizerGeometryR2
open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7
open GroupSchemeFixedPointActionR8 GroupSchemePointEndPowerR11
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open GroupSchemeLangConjugateR12 GroupSchemeNormTransportR12
open FiniteModelFixedActionR12 FiniteModelFixedInclusionR12
open GroupSchemeConjugatedFixedInclusionR12 VirtualFiberProduct
open EvenSymplecticActualInnerCovarianceR69

attribute [local instance]
  Feit.EvenSymplecticNormalizedMatchedR67.overFiniteLimits
  Feit.EvenSymplecticNormalizedMatchedR67.groupFiniteLimits

local macro "retainedCyclicLowerEquiv" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedNormalComparisonR66
    `Feit.EvenSymplecticNormalizedNormalComparisonR66.cyclicLowerEquiv))
local macro "retainedWitnessU" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedMatchedPrefixR67
    `Feit.EvenSymplecticNormalizedMatchedR67.NormalizedCharacterWitness.u))
local macro "retainedWitnessStable" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedMatchedPrefixR67
    `Feit.EvenSymplecticNormalizedMatchedR67.NormalizedCharacterWitness.stable))

attribute [local irreducible]
  Feit.EvenSymplecticNormalizedMatchedR67.CachedPrefix.originalCharacterWitness

local macro "retainedClosedQuotient" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedOrdinaryQuotientsR69
    `Feit.EvenSymplecticNormalizedOrdinaryQuotientsR69.closed_quotient))

private theorem constant_product_data
    (k : Type) [Field k] (GA U : Grp (Over (Spec (CommRingCat.of k))))
    (iU : U ⟶ GA) (c : ℕ)
    (hft : LocallyOfFiniteType GA.X.hom) (hqc : QuasiCompact GA.X.hom)
    (haff : IsAffine GA.X.left) (hi : IsClosedImmersion iU.hom.hom.left)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
    (Qnorm : AlgebraicHomogeneousQuotientStatementR8.QuotientData k GA U iU) :
    SkewEndomorphismNaturalityR8.productMap iU c =
      HomogeneousQuotientFiniteProductR8.inclusion k (Fin c)
        (fun _ => GA) (fun _ => U) (fun _ => iU) ∧
    IsClosedImmersion (SkewEndomorphismNaturalityR8.productMap iU c).hom.hom.left ∧
    LocallyOfFiniteType (CyclicEndomorphismFixedR8.product GA c).X.hom ∧
    QuasiCompact (CyclicEndomorphismFixedR8.product GA c).X.hom ∧
    IsAffine (CyclicEndomorphismFixedR8.product GA c).X.left ∧
    ∃ CQ : AlgebraicHomogeneousQuotientStatementR8.QuotientData k
        (CyclicEndomorphismFixedR8.product GA c) (CyclicEndomorphismFixedR8.product U c)
        (SkewEndomorphismNaturalityR8.productMap iU c),
      ∃ eC : CQ.quotient ≅ ∏ᶜ (fun _ : Fin c => Qnorm.quotient),
        eC.hom = HomogeneousQuotientFiniteProductR8.comparison k (Fin c)
          (fun _ => GA) (fun _ => U) (fun _ => iU) (fun _ => Qnorm) CQ ∧
        CQ.quotientMap ≫ eC.hom =
          Pi.lift (fun a : Fin c =>
            (Pi.π (fun _ : Fin c => GA) a).hom.hom ≫ Qnorm.quotientMap) := by
  have hci : SkewEndomorphismNaturalityR8.productMap iU c =
      HomogeneousQuotientFiniteProductR8.inclusion k (Fin c)
        (fun _ => GA) (fun _ => U) (fun _ => iU) := rfl
  have hclosed : IsClosedImmersion
      (SkewEndomorphismNaturalityR8.productMap iU c).hom.hom.left := by
    rw [hci]
    exact GroupSchemeFiniteProductGeometryR8.inclusion_isClosedImmersion k (Fin c)
      (fun _ => GA) (fun _ => U) (fun _ => iU) (fun _ => hi)
  have hcft : LocallyOfFiniteType (CyclicEndomorphismFixedR8.product GA c).X.hom :=
    GroupSchemeFiniteProductGeometryR8.locallyOfFiniteType k (Fin c) (fun _ => GA)
      (fun _ => hft)
  have hcqc : QuasiCompact (CyclicEndomorphismFixedR8.product GA c).X.hom :=
    GroupSchemeFiniteProductGeometryR8.quasiCompact k (Fin c) (fun _ => GA)
      (fun _ => hqc)
  have hcaff : IsAffine (CyclicEndomorphismFixedR8.product GA c).X.left :=
    GroupSchemeFiniteProductGeometryR8.isAffine k (Fin c) (fun _ => GA) (fun _ => haff)
  letI : LocallyOfFiniteType GA.X.hom := hft
  letI : QuasiCompact GA.X.hom := hqc
  letI : IsClosedImmersion iU.hom.hom.left := hi
  have huft : LocallyOfFiniteType U.X.hom := by
    rw [← iU.hom.hom.w]
    infer_instance
  have huqc : QuasiCompact U.X.hom := by
    rw [← iU.hom.hom.w]
    infer_instance
  let CQ := retainedClosedQuotient k
    (CyclicEndomorphismFixedR8.product GA c) (CyclicEndomorphismFixedR8.product U c)
    (SkewEndomorphismNaturalityR8.productMap iU c) hcft hcqc hcaff hclosed hQuotient
  let eC := HomogeneousQuotientFiniteProductIsoR8.productIso k (Fin c)
    (fun _ => GA) (fun _ => U) (fun _ => iU)
    (fun _ => hft) (fun _ => hqc) (fun _ => haff)
    (fun _ => huft) (fun _ => huqc) (fun _ => hi) (fun _ => Qnorm) CQ hProduct
  exact ⟨hci, hclosed, hcft, hcqc, hcaff, CQ, eC,
    HomogeneousQuotientFiniteProductIsoR8.productIso_hom k (Fin c)
      (fun _ => GA) (fun _ => U) (fun _ => iU)
      (fun _ => hft) (fun _ => hqc) (fun _ => haff)
      (fun _ => huft) (fun _ => huqc) (fun _ => hi) (fun _ => Qnorm) CQ hProduct,
    HomogeneousQuotientFiniteProductIsoR8.productIso_square k (Fin c)
      (fun _ => GA) (fun _ => U) (fun _ => iU)
      (fun _ => hft) (fun _ => hqc) (fun _ => haff)
      (fun _ => huft) (fun _ => huqc) (fun _ => hi) (fun _ => Qnorm) CQ hProduct⟩

/-- Construct the constant source quotient and its canonical comparison at the
actual full cyclic stabilizer cardinal, retaining every original OQ premise. -/
theorem original_constant_product_quotient
    (K : Type) [Field K] [Fintype K] [CharP K 2]
    (n f : ℕ) (hn : 3≤n) (hf : 0<f) (hcard : Nat.card K=2^f)
    (hFieldOrder : orderOf (fieldGenerator K n)=f)
    (hAut : ∀ a : MulAut (symplecticGroup K n),
      ∃ v : symplecticGroup K n, ∃ z : Subgroup.zpowers (fieldGenerator K n),
        a=MulAut.conj v*z.val)
    (hOuter : ∀ z : Subgroup.zpowers (fieldGenerator K n),
      z.val∈(MulAut.conj : symplecticGroup K n →* MulAut (symplecticGroup K n)).range → z=1)
    {G : Type*} [Group G]
    {X T D Q Qstar : Type} [Group T] [Group D] [Group Q] [Group Qstar]
    [MulAction (MulAut (symplecticGroup K n)) X]
    (x : X) (M : Subgroup (symplecticGroup K n))
    (lower : MulAction.stabilizer (MulAut (symplecticGroup K n)) x →* MulAut M)
    (dualLevi : X → Subgroup T) (i : D →* T) (s : T) (hs : s≠1)
    (hcentral : dualLevi x=Subgroup.centralizer ({s} : Set T))
    (globalSeries : T → Set (Irr (symplecticGroup K n)))
    (rationalSeries : T → Set (Irr M))
    (phiStar : MulAut T) (chi : Irr (symplecticGroup K n))
    (hchi : chi∈globalSeries s)
    (hfieldCovariance : ∀ k t psi, psi∈globalSeries t ↔
      Irr.automorphism (fieldGenerator K n ^ k) psi∈globalSeries ((phiStar^k) t))
    (hpartition : ∀ t u, (∃ psi, psi∈globalSeries t ∧ psi∈globalSeries u) →
      ∃ d : D, t=i d*u*(i d)⁻¹)
    (hdual : ∀ k, dualLevi ((fieldGenerator K n ^ k) • x)=
      (dualLevi x).map (phiStar^k).toMonoidHom)
    (hclasses : ∀ a b : X,
      (∃ d : D, dualLevi a=(dualLevi b).map (MulAut.conj (i d)).toMonoidHom) →
        ∃ v : symplecticGroup K n, a=MulAut.conj v • b)
    (dualAction : MulAction.stabilizer (MulAut (symplecticGroup K n)) x → MulAut T)
    (hdualNormalizer : ∀ a : MulAction.stabilizer (MulAut (symplecticGroup K n)) x,
      dualLevi (a.val • x)=(dualLevi x).map (dualAction a).toMonoidHom)
    (hglobalCovariance : ∀ a t psi, psi∈globalSeries t ↔
      Irr.automorphism a.val psi∈globalSeries (dualAction a t))
    (hcovariance : ∀ a t psi, psi∈rationalSeries t ↔
      Irr.automorphism (lower a) psi∈rationalSeries (dualAction a t))
    (Fstar : T →* T)
    (hrational : ∀ z, Fstar z=z → ∀ t,
      rationalSeries (z*t*z⁻¹)=rationalSeries t)
    (q : primalNormalizer (S := symplecticGroup K n) x →* Q)
    (hq : Function.Surjective q)
    (qstar : ((Subgroup.normalizer (dualLevi x : Set T)).comap i) →* Qstar)
    (duality : Q ≃* Qstar)
    (hrepresentative : ∀ v : primalNormalizer (S := symplecticGroup K n) x,
      ∀ d : ((Subgroup.normalizer (dualLevi x : Set T)).comap i),
      duality (q v)=qstar d → ∃ l : dualLevi x, Fstar (l : T)=(l : T) ∧
        ∀ t∈dualLevi x, dualAction ⟨MulAut.conj (v : symplecticGroup K n),v.property⟩ t=
          ((l : T)*i (d : D))*t*(((l : T)*i (d : D))⁻¹))
    (hqker : q.ker=M.comap (primalNormalizer (S := symplecticGroup K n) x).subtype)
    (hqstar : Function.Surjective qstar)
    (hqstarKer : qstar.ker=(dualLevi x).comap
      (i.comp ((Subgroup.normalizer (dualLevi x : Set T)).comap i).subtype))
    (hLeviInner : ∀ m : M,
      MulAut.conj (m : symplecticGroup K n)∈
        MulAction.stabilizer (MulAut (symplecticGroup K n)) x)
    (hLowerInner : ∀ m : M,
      lower ⟨MulAut.conj (m : symplecticGroup K n),hLeviInner m⟩=MulAut.conj m)
    (hnonempty : ∃ psi, psi∈rationalSeries s)
    (hLowerPartition : ∀ d : ((Subgroup.normalizer (dualLevi x : Set T)).comap i),
      (∃ psi, psi∈rationalSeries (i (d : D)*s*(i (d : D))⁻¹) ∧
        psi∈rationalSeries s) →
        ∃ l : (dualLevi x).comap
          (i.comp ((Subgroup.normalizer (dualLevi x : Set T)).comap i).subtype),
          i (d : D)*s*(i (d : D))⁻¹=i (l.val : D)*s*(i (l.val : D))⁻¹)
    (frob : MulAut G) (e : symplecticGroup K n →* G)
    (he : Function.Injective e)
    (hfixed : ∀ g : G, (frob^f) g=g ↔ ∃ v : symplecticGroup K n, e v=g)
    (hphi : ∀ v : symplecticGroup K n, e (fieldGenerator K n v)=frob (e v))
    (primalLevi : X → Subgroup G)
    (hLevi : ∀ v : symplecticGroup K n, e v∈primalLevi x ↔ v∈M)
    (hLeviAction : ∀ k (y : symplecticGroup K n),
      primalLevi ((MulAut.conj y*fieldGenerator K n ^ k) • x)=
        (primalLevi x).map (MulAut.conj (e y)*frob^k).toMonoidHom)
    (hFstable : (primalLevi x).map (frob^f).toMonoidHom=primalLevi x)
    (hLangLevi : Function.Surjective
      (fun v : primalLevi x => v⁻¹*leviRestriction (primalLevi x) (frob^f) hFstable v))
    (hLangRoot : ∀ k, 0<k → Function.Surjective (fun v : G => v⁻¹*(frob^k) v))
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (symplecticGroup K n → cyclotomicClosure)) (rankSign : ℕ)
    (hSigned : ∀ eta : Irr (symplecticGroup K n), eta∈globalSeries s →
      ∃! beta : Irr M, beta∈rationalSeries s ∧
        ∀ g, eta g=((-1 : cyclotomicClosure)^rankSign * R beta.closureValue g : ℂ))
    (hGalois : ∀ beta : Irr M, beta∈rationalSeries s →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (g : symplecticGroup K n),
        R (fun m => tau (beta.closureValue m)) g=tau (R beta.closureValue g))
    (hDLCovariance : ∀ z : MulAction.stabilizer (MulAut (symplecticGroup K n)) x,
      (∀ eta, eta∈rationalSeries s ↔ Irr.automorphism (lower z) eta∈rationalSeries s) →
      ∀ beta : Irr M, beta∈rationalSeries s → ∀ g : symplecticGroup K n,
        R (Irr.automorphism (lower z) beta).closureValue g=
          R beta.closureValue (z.val.symm g))
    (hRestriction : ∀ (z : MulAction.stabilizer (MulAut (symplecticGroup K n)) x) (m : M),
      (lower z m : symplecticGroup K n)=z.val m)
    (n0 t : ℕ) (blockSize : Fin (t+1) → ℕ)
    (hblockPositive : ∀ j, 0 < blockSize j)
    (hrank : n = n0 + ∑ j, blockSize j)
    (hOrderAmbient : (Nat.card (symplecticGroup K n)).factorization 2 = f * n^2)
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
    (eFixed : symplecticGroup K n ≃* fixedPoints k (Phi^f))
    (heFixed : ∀ v, (eFixed v).val = pointEquiv (e v))
    (eLevi : M ≃* fixedPoints k FH)
    (heLevi : ∀ m : M, pointMap k iota (eLevi m).val = pointEquiv (e (m : symplecticGroup K n)))
    (hSchemeRestriction : ∀ (j : ℕ) (z : symplecticGroup K n), 0<j →
      (MulAut.conj z * fieldGenerator K n^j) • x = x →
      ∃ tau : End H,
        tau ≫ iota = iota ≫ (innerEnd k GA (pointEquiv (e z)) * Phi^j))
    {U : Grp (Over (Spec (CommRingCat.of k)))}
    (iU : U ⟶ GA) (sU0 : M → Aut U)
    (hsU0 : ∀ m : M, HomogeneousQuotientTranslationsR8.Normalizes k (i := iU)
      ((pointEquiv.toMonoidHom.comp e) (m : symplecticGroup K n)) (sU0 m).hom)
    (J : Grp (Over (Spec (CommRingCat.of k)))) (j : J ⟶ GA)
    (hi0 : IsClosedImmersion iU.hom.hom.left)
    (hj0 : IsClosedImmersion j.hom.hom.left)
    (hImage0 : (iU ≫ (Phi ^ f)).hom.hom.left.ker = j.hom.hom.left.ker)
    (hft : LocallyOfFiniteType GA.X.hom) (hqc : QuasiCompact GA.X.hom)
    (haff : IsAffine GA.X.left)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k) :
  let W := Feit.EvenSymplecticNormalizedMatchedR67.CachedPrefix.originalCharacterWitness
    (K := K) (n := n) (f := f) (hn := hn)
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
  let u := retainedWitnessU W
  let MP := M.map (MulAut.conj u⁻¹).toMonoidHom
  let eta := pointEquiv.toMonoidHom.comp e
  let psi := fieldGenerator K n ^
    (orderOf (fieldGenerator K n) /
      Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K n) chi))
  let hMP : MP.map psi.toMonoidHom = MP := retainedWitnessStable W
  let c := Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K n) chi)
  let ip := conjugatedInclusion k iU ((eta u)⁻¹)
  let jp := conjugatedInclusion k j ((eta u)⁻¹)
  (
  ((let c := Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K n) chi)
      let d := orderOf (fieldGenerator K n) / c
      let rGeom := c - 1
      let selectedPhi := (fieldGenerator K n) ^ d
      let B := CyclicLiftQuotientR14.carrier selectedPhi MP 1
      let MC := (normal selectedPhi).subgroupOf B
      let b := CyclicLiftQuotientR14.generator selectedPhi MP 1
      let etaN := normalPoints k GA selectedPhi eta
      let Kactual := actualInnerAction k GA selectedPhi MP eta
      orderOf (QuotientGroup.mk' MC b) = rGeom + 1 ∧
        Subgroup.zpowers (QuotientGroup.mk' MC b) = ⊤ ∧
        (∀ m, (Kactual m).hom ≫ (Phi ^ d) =
          (Phi ^ d) ≫ (Kactual (conjugationAction MC b m)).hom) ∧
        (∀ (m : MC) (a : normal selectedPhi), etaN a ≫ (Kactual m).hom.hom.hom =
          etaN (SkewLeviFiberProduct.action (normal selectedPhi) B m.val a)) ∧
        (∀ a : normal selectedPhi, etaN a ≫ (Phi ^ d).hom.hom =
          etaN (SkewLeviFiberProduct.action (normal selectedPhi) B b a)) ∧
        (Phi ^ d) ^ (rGeom + 1) = (Phi ^ f) ≫
          (Kactual (CyclicQuotientActionExtension.powerElement MC b)).hom) ∧
    (∀ m : (normal psi).subgroupOf (CyclicLiftQuotientR14.carrier psi MP 1),
        conjugatedInclusion k iU ((eta u)⁻¹) ≫
            (actualInnerAction k GA psi MP eta m).hom =
          (sU0 (((MulAut.conj u⁻¹).subgroupMap M).symm
            ((retainedCyclicLowerEquiv psi MP hMP).symm m))).hom ≫
              conjugatedInclusion k iU ((eta u)⁻¹))) ∧
    IsClosedImmersion (conjugatedInclusion k iU ((eta u)⁻¹)).hom.hom.left ∧
    IsClosedImmersion (conjugatedInclusion k j ((eta u)⁻¹)).hom.hom.left ∧
    ((conjugatedInclusion k iU ((eta u)⁻¹)) ≫ (Phi ^ f)).hom.hom.left.ker =
      (conjugatedInclusion k j ((eta u)⁻¹)).hom.hom.left.ker ∧
    Nonempty
      (AlgebraicHomogeneousQuotientStatementR8.QuotientData k GA U
          (conjugatedInclusion k iU ((eta u)⁻¹)) ×
        AlgebraicHomogeneousQuotientStatementR8.QuotientData k GA J
          (conjugatedInclusion k j ((eta u)⁻¹)))
  ) ∧
    ∃ pair : AlgebraicHomogeneousQuotientStatementR8.QuotientData k GA U ip ×
        AlgebraicHomogeneousQuotientStatementR8.QuotientData k GA J jp,
    SkewEndomorphismNaturalityR8.productMap ip c =
      HomogeneousQuotientFiniteProductR8.inclusion k (Fin c)
        (fun _ => GA) (fun _ => U) (fun _ => ip) ∧
    IsClosedImmersion (SkewEndomorphismNaturalityR8.productMap ip c).hom.hom.left ∧
    LocallyOfFiniteType (CyclicEndomorphismFixedR8.product GA c).X.hom ∧
    QuasiCompact (CyclicEndomorphismFixedR8.product GA c).X.hom ∧
    IsAffine (CyclicEndomorphismFixedR8.product GA c).X.left ∧
    ∃ CQ : AlgebraicHomogeneousQuotientStatementR8.QuotientData k
        (CyclicEndomorphismFixedR8.product GA c) (CyclicEndomorphismFixedR8.product U c)
        (SkewEndomorphismNaturalityR8.productMap ip c),
      ∃ eC : CQ.quotient ≅ ∏ᶜ (fun _ : Fin c => pair.1.quotient),
        eC.hom = HomogeneousQuotientFiniteProductR8.comparison k (Fin c)
          (fun _ => GA) (fun _ => U) (fun _ => ip) (fun _ => pair.1) CQ ∧
        CQ.quotientMap ≫ eC.hom =
          Pi.lift (fun a : Fin c =>
            (Pi.π (fun _ : Fin c => GA) a).hom.hom ≫ pair.1.quotientMap) := by
  intro W u MP eta psi hMP c ip jp
  have hOQ := Feit.EvenSymplecticNormalizedOrdinaryQuotientsR69.original_normalized_ordinary_quotients
    (K := K) (n := n) (f := f) (hn := hn)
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
    (U := U) (iU := iU) (sU0 := sU0) (hsU0 := hsU0)
    (J := J) (j := j) (hi0 := hi0) (hj0 := hj0) (hImage0 := hImage0)
    (hft := hft) (hqc := hqc) (haff := haff) (hQuotient := hQuotient)
  let pair : AlgebraicHomogeneousQuotientStatementR8.QuotientData k GA U ip ×
      AlgebraicHomogeneousQuotientStatementR8.QuotientData k GA J jp :=
    Classical.choice hOQ.2.2.2.2
  have hC := constant_product_data k GA U ip c hft hqc haff hOQ.2.1
    hQuotient hProduct pair.1
  exact ⟨hOQ, pair, hC⟩

end Feit.EvenSymplecticNormalizedConstantQuotientR69
