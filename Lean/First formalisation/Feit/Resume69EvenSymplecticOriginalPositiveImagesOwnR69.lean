import Feit.AxiomGate
import Feit.EvenSymplecticOriginalPositiveImagesR69

/-! Focused audit of the SAME original positive-image application. Full selected
and parent contracts are compared at rigid universes. Cached image and terminal
map contracts are checked separately. Positive raw VALUE occurrence is bounded;
actual argument identity remains a source and complete-output review duty.
Generated mathematical values are checked by unfiltered inventory, not expanded.
No image, transition or quotient theorem is re-proved by this audit. -/
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.proofs true
set_option pp.deepTerms true

open Feit Lean Meta Elab Command
open CategoryTheory AlgebraicGeometry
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

universe uImageG

set_option hygiene false in
run_cmd do
  liftTermElabM do
    let expectedChain ← Lean.Elab.Term.elabTerm (← `(term|
∀
    (k : Type) [Field k] (DI : EvenDTrialityVaryingImagesR55.Data k)
    (J : Grp (Over (Spec (CommRingCat.of k)))) (j : J ⟶ DI.G)
    (hj : IsClosedImmersion j.hom.hom.left) (r : ℕ) (F : End DI.G)
    (hpower : DI.psi ^ (r + 1) = F)
    (hImage : (DI.i ≫ F).hom.hom.left.ker = j.hom.hom.left.ker),
  let Htail := fun t : Fin r => (EvenDTrialityVaryingImagesR55.image DI (t.val + 1)).J
  let iTail := fun t : Fin r => (EvenDTrialityVaryingImagesR55.image DI (t.val + 1)).j
  let VH := fun t : Fin (r + 1) =>
    Fin.cases (motive := fun _ => Grp (Over (Spec (CommRingCat.of k)))) DI.U Htail t
  let vi := fun t : Fin (r + 1) =>
    Fin.cases (motive := fun t => VH t ⟶ DI.G) DI.i iTail t
  LocallyOfFiniteType DI.U.X.hom ∧ QuasiCompact DI.U.X.hom ∧
    LocallyOfFiniteType J.X.hom ∧ QuasiCompact J.X.hom ∧
    (∀ t, IsClosedImmersion (iTail t).hom.hom.left) ∧
    (∀ t, (DI.i ≫ DI.psi ^ (t.val + 1)).hom.hom.left.ker =
      (iTail t).hom.hom.left.ker) ∧
    (∀ t, LocallyOfFiniteType (Htail t).X.hom) ∧
    (∀ t, QuasiCompact (Htail t).X.hom) ∧
    ∃ ss : ∀ t : Fin r, VH t.castSucc ⟶ VH t.succ,
      (∀ t, vi t.castSucc ≫ DI.psi = ss t ≫ vi t.succ) ∧
      ∃ s0 : VH (Fin.last r) ⟶ J,
        vi (Fin.last r) ≫ DI.psi = s0 ≫ j)) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    for (target, expected0, universeCount, rigid) in #[
      (Lean.mkPrivateNameCore `Feit.EvenSymplecticOriginalPositiveImagesR69 `Feit.EvenSymplecticOriginalPositiveImagesR69.selected_image_chain, expectedChain, 0, false)] do
      let info ← getConstInfo target
      unless info.levelParams.length == universeCount do
        throwError "Unexpected universe arity {target}: {info.levelParams}"
      let expected ← instantiateMVars expected0
      let level := if rigid then Level.param `uImageG else Level.zero
      let actual := info.type.instantiateLevelParams info.levelParams (List.replicate universeCount level)
      for e in #[expected,actual] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean exact contract {target}"
      unless (← isDefEq actual expected) do throwError "Wrong complete contract {target}"
      let after ← instantiateMVars expected
      if after.hasMVar || after.hasFVar || after.hasLooseBVars then
        throwError "Comparison left an open contract {target}"
      logInfo m!"FEIT_EXACT_TYPE_PASS {target}: universeArity={universeCount} rigidOriginal={rigid}"

set_option hygiene false in
run_cmd do
  liftTermElabM do
    let expectedParent ← Lean.Elab.Term.elabTerm (← `(term|
∀
    (K : Type) [Field K] [Fintype K] [CharP K 2]
    (n f : ℕ) (hn : 3≤n) (hf : 0<f) (hcard : Nat.card K=2^f)
    (hFieldOrder : orderOf (fieldGenerator K n)=f)
    (hAut : ∀ a : MulAut (symplecticGroup K n),
      ∃ v : symplecticGroup K n, ∃ z : Subgroup.zpowers (fieldGenerator K n),
        a=MulAut.conj v*z.val)
    (hOuter : ∀ z : Subgroup.zpowers (fieldGenerator K n),
      z.val∈(MulAut.conj : symplecticGroup K n →* MulAut (symplecticGroup K n)).range → z=1)
    {G : Type uImageG} [Group G]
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
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k),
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
          (conjugatedInclusion k j ((eta u)⁻¹))))) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    for (target, expected0, universeCount, rigid) in #[
      (`Feit.EvenSymplecticNormalizedOrdinaryQuotientsR69.original_normalized_ordinary_quotients, expectedParent, 1, true)] do
      let info ← getConstInfo target
      unless info.levelParams.length == universeCount do
        throwError "Unexpected universe arity {target}: {info.levelParams}"
      let expected ← instantiateMVars expected0
      let level := if rigid then Level.param `uImageG else Level.zero
      let actual := info.type.instantiateLevelParams info.levelParams (List.replicate universeCount level)
      for e in #[expected,actual] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean exact contract {target}"
      unless (← isDefEq actual expected) do throwError "Wrong complete contract {target}"
      let after ← instantiateMVars expected
      if after.hasMVar || after.hasFVar || after.hasLooseBVars then
        throwError "Comparison left an open contract {target}"
      logInfo m!"FEIT_EXACT_TYPE_PASS {target}: universeArity={universeCount} rigidOriginal={rigid}"

set_option hygiene false in
run_cmd do
  liftTermElabM do
    let expectedOriginal ← Lean.Elab.Term.elabTerm (← `(term|
∀
    (K : Type) [Field K] [Fintype K] [CharP K 2]
    (n f : ℕ) (hn : 3≤n) (hf : 0<f) (hcard : Nat.card K=2^f)
    (hFieldOrder : orderOf (fieldGenerator K n)=f)
    (hAut : ∀ a : MulAut (symplecticGroup K n),
      ∃ v : symplecticGroup K n, ∃ z : Subgroup.zpowers (fieldGenerator K n),
        a=MulAut.conj v*z.val)
    (hOuter : ∀ z : Subgroup.zpowers (fieldGenerator K n),
      z.val∈(MulAut.conj : symplecticGroup K n →* MulAut (symplecticGroup K n)).range → z=1)
    {G : Type uImageG} [Group G]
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
    (hImages : EvenDTrialityA1CubedImageSourceR55.AffineImageStatement k),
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
  let c := Nat.card (CyclicCharacterStabilizerR12.stabilizer (fieldGenerator K n) chi)
  let d := orderOf (fieldGenerator K n) / c
  let r := c - 1
  let ip := conjugatedInclusion k iU ((eta u)⁻¹)
  let jp := conjugatedInclusion k j ((eta u)⁻¹)
  ∃ pair : AlgebraicHomogeneousQuotientStatementR8.QuotientData k GA U ip ×
      AlgebraicHomogeneousQuotientStatementR8.QuotientData k GA J jp,
    ∃ hi : IsClosedImmersion ip.hom.hom.left,
    ∃ hj : IsClosedImmersion jp.hom.hom.left,
    let DI : EvenDTrialityVaryingImagesR55.Data k :=
      ⟨U, GA, ip, Phi ^ d, hi, hft, hqc, haff, hImages⟩
    (r + 1 = c ∧ 0 < d ∧ (Phi ^ d) ^ (r + 1) = Phi ^ f) ∧
    (EvenDTrialityVaryingImagesR55.image DI 0).J = U ∧
    (EvenDTrialityVaryingImagesR55.image DI 0).j = ip ∧
  (
  let Htail := fun t : Fin r => (EvenDTrialityVaryingImagesR55.image DI (t.val + 1)).J
  let iTail := fun t : Fin r => (EvenDTrialityVaryingImagesR55.image DI (t.val + 1)).j
  let VH := fun t : Fin (r + 1) =>
    Fin.cases (motive := fun _ => Grp (Over (Spec (CommRingCat.of k)))) DI.U Htail t
  let vi := fun t : Fin (r + 1) =>
    Fin.cases (motive := fun t => VH t ⟶ DI.G) DI.i iTail t
  LocallyOfFiniteType DI.U.X.hom ∧ QuasiCompact DI.U.X.hom ∧
    LocallyOfFiniteType J.X.hom ∧ QuasiCompact J.X.hom ∧
    (∀ t, IsClosedImmersion (iTail t).hom.hom.left) ∧
    (∀ t, (DI.i ≫ DI.psi ^ (t.val + 1)).hom.hom.left.ker =
      (iTail t).hom.hom.left.ker) ∧
    (∀ t, LocallyOfFiniteType (Htail t).X.hom) ∧
    (∀ t, QuasiCompact (Htail t).X.hom) ∧
    ∃ ss : ∀ t : Fin r, VH t.castSucc ⟶ VH t.succ,
      (∀ t, vi t.castSucc ≫ DI.psi = ss t ≫ vi t.succ) ∧
      ∃ s0 : VH (Fin.last r) ⟶ J,
        vi (Fin.last r) ≫ DI.psi = s0 ≫ jp
  ))) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    for (target, expected0, universeCount, rigid) in #[
      (`Feit.EvenSymplecticOriginalPositiveImagesR69.original_selected_positive_images, expectedOriginal, 1, true)] do
      let info ← getConstInfo target
      unless info.levelParams.length == universeCount do
        throwError "Unexpected universe arity {target}: {info.levelParams}"
      let expected ← instantiateMVars expected0
      let level := if rigid then Level.param `uImageG else Level.zero
      let actual := info.type.instantiateLevelParams info.levelParams (List.replicate universeCount level)
      for e in #[expected,actual] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean exact contract {target}"
      unless (← isDefEq actual expected) do throwError "Wrong complete contract {target}"
      let after ← instantiateMVars expected
      if after.hasMVar || after.hasFVar || after.hasLooseBVars then
        throwError "Comparison left an open contract {target}"
      logInfo m!"FEIT_EXACT_TYPE_PASS {target}: universeArity={universeCount} rigidOriginal={rigid}"

set_option hygiene false in
run_cmd do
  liftTermElabM do
    let expectedImage ← Lean.Elab.Term.elabTerm (← `(term|
∀ {k : Type} [Field k] (D : EvenDTrialityVaryingImagesR55.Data k) (n : ℕ),
  EvenDTrialityA1CubedImageSourceR55.ImageFactor k (D.i ≫ D.psi ^ n))) none
    let expectedTransition ← Lean.Elab.Term.elabTerm (← `(term|
∀ {k : Type} [Field k] (D : EvenDTrialityVaryingImagesR55.Data k) (n : ℕ),
  (EvenDTrialityVaryingImagesR55.image D n).J ⟶
    (EvenDTrialityVaryingImagesR55.image D (n+1)).J)) none
    let expectedSquare ← Lean.Elab.Term.elabTerm (← `(term|
∀ {k : Type} [Field k] (D : EvenDTrialityVaryingImagesR55.Data k) (n : ℕ),
  (EvenDTrialityVaryingImagesR55.image D n).j ≫ D.psi =
    EvenDTrialityVaryingImagesR55.transition D n ≫
      (EvenDTrialityVaryingImagesR55.image D (n+1)).j)) none
    let expectedTransitionKernel ← Lean.Elab.Term.elabTerm (← `(term|
∀ {k : Type} [Field k] (D : EvenDTrialityVaryingImagesR55.Data k) (n : ℕ),
  ((EvenDTrialityVaryingImagesR55.image D n).j ≫ D.psi).hom.hom.left.ker =
    (EvenDTrialityVaryingImagesR55.image D (n+1)).j.hom.hom.left.ker)) none
    let expectedImageKernel ← Lean.Elab.Term.elabTerm (← `(term|
∀ {k : Type} [Field k]
  {U G : Grp (Over (Spec (CommRingCat.of k)))} {f : U ⟶ G}
  (D : EvenDTrialityA1CubedImageSourceR55.ImageFactor k f) (haff : IsAffine G.X.left),
  f.hom.hom.left.ker = D.j.hom.hom.left.ker)) none
    let expectedLift ← Lean.Elab.Term.elabTerm (← `(term|
∀ (k : Type) [Field k] {G H J : Grp (Over (Spec (CommRingCat.of k)))}
  (j : J ⟶ G) (f : H ⟶ G) (hj : IsClosedImmersion j.hom.hom.left)
  (hk : j.hom.hom.left.ker ≤ f.hom.hom.left.ker),
  H ⟶ J)) none
    let expectedLiftFac ← Lean.Elab.Term.elabTerm (← `(term|
∀ (k : Type) [Field k] {G H J : Grp (Over (Spec (CommRingCat.of k)))}
  (j : J ⟶ G) (f : H ⟶ G) (hj : IsClosedImmersion j.hom.hom.left)
  (hk : j.hom.hom.left.ker ≤ f.hom.hom.left.ker),
  ClosedGroupSchemeFactorR8.lift k j f hj hk ≫ j = f)) none
    let expectedPeriod ← Lean.Elab.Term.elabTerm (← `(term|
∀ {S : Type} [Group S] [Finite S] (phi : MulAut S) (chi : Irr S)
  (f : ℕ) (hFieldOrder : orderOf phi = f),
  let c := Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)
  let d := orderOf phi / c
  let rGeom := c - 1
  0 < c ∧ rGeom + 1 = c ∧ 0 < d ∧ d * (rGeom + 1) = f)) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    for (target, expected0, universeCount, rigid) in #[
      (`Feit.EvenDTrialityVaryingImagesR55.image, expectedImage, 0, false),
      (`Feit.EvenDTrialityVaryingImagesR55.transition, expectedTransition, 0, false),
      (`Feit.EvenDTrialityVaryingImagesR55.transition_square, expectedSquare, 0, false),
      (`Feit.EvenDTrialityVaryingImagesR55.transition_kernel, expectedTransitionKernel, 0, false),
      (`Feit.EvenDTrialityA1CubedImageSourceR55.ImageFactor.kernel, expectedImageKernel, 0, false),
      (`Feit.ClosedGroupSchemeFactorR8.lift, expectedLift, 1, false),
      (`Feit.ClosedGroupSchemeFactorR8.lift_fac, expectedLiftFac, 1, false),
      (`Feit.EvenSymplecticSelectedReturnR69.canonical_period_data, expectedPeriod, 0, false)] do
      let info ← getConstInfo target
      unless info.levelParams.length == universeCount do
        throwError "Unexpected universe arity {target}: {info.levelParams}"
      let expected ← instantiateMVars expected0
      let level := if rigid then Level.param `uImageG else Level.zero
      let actual := info.type.instantiateLevelParams info.levelParams (List.replicate universeCount level)
      for e in #[expected,actual] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean exact contract {target}"
      unless (← isDefEq actual expected) do throwError "Wrong complete contract {target}"
      let after ← instantiateMVars expected
      if after.hasMVar || after.hasFVar || after.hasLooseBVars then
        throwError "Comparison left an open contract {target}"
      logInfo m!"FEIT_EXACT_TYPE_PASS {target}: universeArity={universeCount} rigidOriginal={rigid}"

feit_assert_module_axioms Feit.EvenSymplecticOriginalPositiveImagesR69
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticOriginalPositiveImagesR69.original_selected_positive_images

run_cmd do
  liftTermElabM do
    let moduleName := `Feit.EvenSymplecticOriginalPositiveImagesR69
    let privateName := Lean.mkPrivateNameCore moduleName
    for (target, theoremKind) in #[
        (privateName (moduleName ++ `selected_image_chain), true),
        (moduleName ++ `original_selected_positive_images, true)] do
      let info ← getConstInfo target
      if info.isUnsafe || info.isPartial then throwError "Unsafe/partial authored mathematics {target}"
      match info with
      | .thmInfo _ => unless theoremKind do throwError "Expected ordinary definition {target}"
      | .defnInfo _ => if theoremKind then throwError "Expected theorem {target}"
      | _ => throwError "Wrong authored declaration kind {target}"
      let some value := info.value? (allowOpaque := true) | throwError "Missing authored VALUE {target}"
      for e in #[info.type,value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean authored TYPE/VALUE {target}"
      if theoremKind then
        unless (← isProp info.type) do throwError "Authored theorem result is not a proposition {target}"
      logInfo m!"FEIT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars} unsafe={info.isUnsafe} partial={info.isPartial}"
      for (label,e) in #[("TYPE",info.type),("VALUE",value)] do
        let rendered := (← ppExpr e).pretty
        if rendered.length > 150000 then throwError "Selected display exceeds150000 characters {target}"
        logInfo m!"FEIT_{label} {target}: {rendered}"
        logInfo m!"FEIT_DISPLAY_LIMIT {target} {label}: chars={rendered.length} hasEllipsis={rendered.contains '⋯'}"
      logInfo m!"FEIT_AXIOMS {target}: {← Lean.collectAxioms target}"

run_cmd do
  liftTermElabM do
    let info ← getConstInfo `Feit.EvenSymplecticOriginalPositiveImagesR69.original_selected_positive_images
    let expose (ex : Expr) (label : String) (next : Expr → Expr → MetaM Unit) : MetaM Unit := do
      unless ex.isAppOfArity ``Exists 2 do throwError "Missing selected witness {label}"
      let args := ex.getAppArgs
      let .lam n ty body bi := args[1]! | throwError "Expected literal witness predicate {label}"
      logInfo m!"FEIT_SELECTED_WITNESS {label}: {ty}"
      withLocalDecl n bi ty fun x => next x (body.instantiate1 x)
    let rec contexts (fuel : Nat) (e : Expr) (seen wanted : Nat) (label : String)
        (next : Expr → MetaM Unit) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Context bound exhausted {label}"
      | fuel+1 =>
        match e with
        | .letE n t v b _ =>
          logInfo m!"FEIT_CONTEXT {label} {seen} {n}: {t} := {v}"
          withLetDecl n t v fun x => contexts fuel (b.instantiate1 x) (seen+1) wanted label next
        | .mdata _ b => contexts fuel b seen wanted label next
        | _ =>
          unless seen == wanted do throwError "Wrong context count {label}: {seen}"
          next e
    let rec visit (fuel : Nat) (e : Expr) (domains lets : Nat) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Original telescope exceeds192 nodes"
      | fuel+1 =>
        match e with
        | .forallE n t b bi =>
          logInfo m!"FEIT_ORIGINAL_DOMAIN {domains} {n}: {t}"
          withLocalDecl n bi t fun x => visit fuel (b.instantiate1 x) (domains+1) lets
        | .letE n t v b _ =>
          logInfo m!"FEIT_ORIGINAL_CONTEXT {lets} {n}: {t} := {v}"
          withLetDecl n t v fun x => visit fuel (b.instantiate1 x) domains (lets+1)
        | .mdata _ b => visit fuel b domains lets
        | _ =>
          unless domains == 120 && lets == 6 do throwError "Wrong original input/context count"
          unless e.isAppOfArity ``And 2 do throwError "Missing inherited OQ and image chain"
          let outer := e.getAppArgs
          let mut inherited := outer[0]!
          for ix in [:4] do
            unless inherited.isAppOfArity ``And 2 do throwError "Missing inherited OQ clause {ix}"
            let parts := inherited.getAppArgs
            logInfo m!"FEIT_INHERITED_RESULT {ix}: {parts[0]!}"
            inherited := parts[1]!
          unless inherited.isAppOfArity ``Nonempty 1 do throwError "Missing inherited ordinary pair"
          logInfo m!"FEIT_INHERITED_RESULT 4: {inherited}"
          contexts 16 outer[1]! 0 5 "selected" fun selected => do
            expose selected "pair" fun _ pairBody => do
              expose pairBody "hi" fun _ hiBody => do
                expose hiBody "hj" fun _ hjBody => do
                  contexts 4 hjBody 0 1 "DI" fun imageBody => do
                    unless imageBody.isAppOfArity ``And 2 do throwError "Missing actual period facts"
                    let imageParts := imageBody.getAppArgs
                    let mut period := imageParts[0]!
                    for ix in [:2] do
                      unless period.isAppOfArity ``And 2 do throwError "Missing period clause {ix}"
                      let p := period.getAppArgs
                      logInfo m!"FEIT_PERIOD_RESULT {ix}: {p[0]!}"
                      period := p[1]!
                    logInfo m!"FEIT_PERIOD_RESULT 2: {period}"
                    let mut tail := imageParts[1]!
                    for ix in [:2] do
                      unless tail.isAppOfArity ``And 2 do throwError "Missing literal zero-image clause {ix}"
                      let p := tail.getAppArgs
                      logInfo m!"FEIT_ZERO_RESULT {ix}: {p[0]!}"
                      tail := p[1]!
                    contexts 12 tail 0 4 "chain" fun chainBody => do
                      let mut facts := chainBody
                      for ix in [:8] do
                        unless facts.isAppOfArity ``And 2 do throwError "Missing image-chain clause {ix}"
                        let p := facts.getAppArgs
                        logInfo m!"FEIT_CHAIN_RESULT {ix}: {p[0]!}"
                        facts := p[1]!
                      expose facts "ss" fun _ ssBody => do
                        unless ssBody.isAppOfArity ``And 2 do throwError "Missing adjacent square and terminal"
                        let p := ssBody.getAppArgs
                        logInfo m!"FEIT_CHAIN_RESULT 8: {p[0]!}"
                        expose p[1]! "s0" fun _ terminal => do
                          logInfo m!"FEIT_CHAIN_RESULT 9: {terminal}"
          logInfo m!"FEIT_ORIGINAL_COUNT domains={domains} contexts={lets} inherited=5 selectedContexts=5 DIContexts=1 chainContexts=4 period=3 zero=2 chain=10 witnesses=5"
    visit 192 info.type 0 0

run_cmd do
  let prefixNs := `Feit.EvenSymplecticNormalizedMatchedR67
  let prefixPrivate := Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedMatchedPrefixR67
  for target in #[
      `Feit.EvenDTrialityVaryingImagesR55.image,
      `Feit.EvenDTrialityVaryingImagesR55.transition,
      `Feit.EvenDTrialityVaryingImagesR55.transition_square,
      `Feit.EvenDTrialityVaryingImagesR55.transition_kernel,
      `Feit.EvenDTrialityA1CubedImageSourceR55.ImageFactor.kernel,
      `Feit.ClosedGroupSchemeFactorR8.lift,
      `Feit.ClosedGroupSchemeFactorR8.lift_fac,
      `Feit.EvenSymplecticSelectedReturnR69.canonical_period_data,
      `Feit.EvenSymplecticNormalizedOrdinaryQuotientsR69.original_normalized_ordinary_quotients,
      `Feit.EvenDTrialityA1CubedImageSourceR55.AffineImageStatement,
      `Feit.EvenSymplecticNormalizedMatchedR67.CachedPrefix.originalCharacterWitness,
      Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedNormalComparisonR66
        `Feit.EvenSymplecticNormalizedNormalComparisonR66.cyclicLowerEquiv,
      prefixPrivate (prefixNs ++ `NormalizedCharacterWitness.u),
      prefixPrivate (prefixNs ++ `NormalizedCharacterWitness.stable)] do
    let info ← getConstInfo target
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial cached mathematical provider {target}"
    let some value := info.value? (allowOpaque := true) | throwError "Missing cached VALUE {target}"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean cached provider {target}"
    let axioms ← Lean.collectAxioms target
    for a in axioms do
      unless #[`propext,`Classical.choice,`Quot.sound].contains a do
        throwError "Unexpected cached axiom {target}: {a}"
    logInfo m!"FEIT_CACHED_TYPE {target}: {info.type}"
    logInfo m!"FEIT_CACHED_UNIVERSES {target}: {info.levelParams}"
    logInfo m!"FEIT_CACHED_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars} unsafe={info.isUnsafe} partial={info.isPartial}"
    logInfo m!"FEIT_CACHED_AXIOMS {target}: {axioms}"

run_cmd do
  let name := `Feit.EvenDTrialityVaryingImagesR55.Data
  let info ← getConstInfo name
  let .inductInfo ind := info | throwError "R55 Data is not an inductive structure"
  unless ind.numParams == 2 && ind.ctors == [`Feit.EvenDTrialityVaryingImagesR55.Data.mk] do
    throwError "Unexpected R55 Data parameters/constructors"
  let ctor ← getConstInfo `Feit.EvenDTrialityVaryingImagesR55.Data.mk
  let .ctorInfo ci := ctor | throwError "Missing R55 Data constructor"
  unless ci.numParams == 2 && ci.numFields == 9 do throwError "Expected exact nine Data fields"
  for target in #[name,`Feit.EvenDTrialityVaryingImagesR55.Data.mk] do
    let current ← getConstInfo target
    if current.isUnsafe || current.isPartial then throwError "Unsafe/partial Data interface"
    let t := current.type
    if t.hasSorry || t.hasSyntheticSorry || t.hasMVar || t.hasFVar || t.hasLooseBVars then
      throwError "Unclean Data interface"
    let axioms ← Lean.collectAxioms target
    for a in axioms do
      unless #[`propext,`Classical.choice,`Quot.sound].contains a do throwError "Unexpected Data axiom {a}"
    logInfo m!"FEIT_DATA_TYPE {target}: {t}"
    logInfo m!"FEIT_DATA_FLAGS {target}: sorry={t.hasSorry} synthetic={t.hasSyntheticSorry} mvar={t.hasMVar} fvar={t.hasFVar} loose={t.hasLooseBVars} storedValue={current.value?.isSome} axioms={axioms}"

-- Two positive raw VALUE scans, at most65536 charged pops each/131072 total.
-- No generated/imported-body expansion. Pending terms are reported; complete
-- argument identity remains the source and actual-output review obligation.
run_cmd do
  let moduleName := `Feit.EvenSymplecticOriginalPositiveImagesR69
  let privateName := Lean.mkPrivateNameCore moduleName
  let prefixNs := `Feit.EvenSymplecticNormalizedMatchedR67
  let prefixPrivate := Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedMatchedPrefixR67
  for (target, providers) in #[
      (privateName (moduleName ++ `selected_image_chain), #[
        `Feit.EvenDTrialityVaryingImagesR55.image,
        `Feit.EvenDTrialityVaryingImagesR55.transition,
        `Feit.EvenDTrialityVaryingImagesR55.transition_square,
        `Feit.EvenDTrialityVaryingImagesR55.transition_kernel,
        `Feit.EvenDTrialityA1CubedImageSourceR55.ImageFactor.kernel,
        `Feit.ClosedGroupSchemeFactorR8.lift,
        `Feit.ClosedGroupSchemeFactorR8.lift_fac]),
      (moduleName ++ `original_selected_positive_images, #[
        `Feit.EvenSymplecticNormalizedMatchedR67.CachedPrefix.originalCharacterWitness,
        prefixPrivate (prefixNs ++ `NormalizedCharacterWitness.u),
        prefixPrivate (prefixNs ++ `NormalizedCharacterWitness.stable),
        `Feit.EvenSymplecticNormalizedOrdinaryQuotientsR69.original_normalized_ordinary_quotients,
        `Feit.EvenSymplecticSelectedReturnR69.canonical_period_data,
        `Feit.EvenDTrialityVaryingImagesR55.Data.mk,
        privateName (moduleName ++ `selected_image_chain)])] do
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true) | throwError "Missing selected VALUE"
    let mut pending := [value]
    let mut seen : Array Name := #[]
    let mut visited : Std.HashSet ExprStructEq := {}
    let mut count : Nat := 0
    for _ in [:65536] do
      if providers.all (fun p => seen.contains p) then break
      match pending with
      | [] => break
      | e :: rest =>
        pending := rest
        count := count+1
        let key : ExprStructEq := ⟨e⟩
        if visited.contains key then continue
        visited := visited.insert key
        match e with
        | .const n _ => if !seen.contains n then seen := seen.push n
        | .app f a => pending := f :: a :: pending
        | .lam _ t b _ | .forallE _ t b _ => pending := b :: t :: pending
        | .letE _ t v b _ => pending := v :: b :: t :: pending
        | .mdata _ b | .proj _ _ b => pending := b :: pending
        | _ => pure ()
    for p in providers do
      unless seen.contains p do throwError "Required VALUE edge not seen within65536 {target}: {p}"
      logInfo m!"FEIT_PROVIDER {target} -> {p}: nodes={count} pending={pending.length} positiveOnly=true"
    logInfo m!"FEIT_VALUE_GROUP_TOTAL {target}: nodes={count} maximum=65536"

run_cmd do
  let env ← getEnv
  let moduleName := `Feit.EvenSymplecticOriginalPositiveImagesR69
  let some moduleIndex := env.getModuleIdx? moduleName | throwError "Missing owned module"
  let some data := env.header.moduleData[moduleIndex.toNat]? | throwError "Missing module data"
  let mut count : Nat := 0
  for target in data.constNames do
    let info ← getConstInfo target
    if info.isUnsafe || info.isPartial then throwError "Unsafe or partial owned inventory declaration {target}"
    let some value := info.value? (allowOpaque := true) | throwError "Missing inventory VALUE {target}"
    match info with
    | .defnInfo _ | .thmInfo _ => pure ()
    | _ => throwError "Unexpected inventory declaration kind {target}"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean owned inventory expression {target}"
    logInfo m!"FEIT_INVENTORY {target}: {info.type}"
    logInfo m!"FEIT_INVENTORY_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars} unsafe={info.isUnsafe} partial={info.isPartial}"
    count := count+1
  unless count >= 2 do throwError "Missing authored declarations"
  logInfo m!"FEIT_INVENTORY_TOTAL {count}"
