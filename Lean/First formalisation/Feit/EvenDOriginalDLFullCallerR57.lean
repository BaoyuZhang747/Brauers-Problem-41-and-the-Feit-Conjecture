import Feit.EvenDOriginalDLOperatorR57
import Feit.EvenDOriginalVaryingOperatorR55

/-! Direct original full-stabilizer application of the SAME general DL source.
The raw source, constructed varying geometry, prescribed coordinate induction
and derived ordinary comparison cross the original lower-actor normalization
together. Original point maps are checked in that same package. No equality
to the old private pair or arbitrary ordinary-comparison premise is assumed.
The actual parabolic/finite-point interpretation, normal-radical comparison,
signed series and full-actor applicability remain explicit. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalDLFullCallerR57
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientOrbitR8 CyclicQuotientActionExtension
open CyclicEndomorphismFixedR8 (product)
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open ClassicalCompactSupportInterfaceR8
open EvenDOriginalAmbientFibreR44 EvenDOriginalFibreRestrictionR43
open EvenDOriginalLeviKernelR45 EvenDOriginalLeviKernelIdentitiesR45
open EvenDOriginalLeviKernelFieldR45 EvenDOriginalFieldQuotientR46
open E6O8OriginalKernelCoordinatesR44
open EvenDOriginalBranchEmbeddingR46 VirtualFiberProduct

open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientTranslationsR8 HomogeneousQuotientDescentR8
open GroupSchemeProductNormalizerR8 HomogeneousLangFiberR8
open HomogeneousQuotientFiniteProductR8 HomogeneousQuotientProductNaturalityR8
open HomogeneousQuotientSkewWordR8 HomogeneousQuotientSkewOrbitR8
open HomogeneousQuotientSkewOrbitCoordinatesR8 HomogeneousQuotientIntersectionProductR8
open EvenDTrialityVaryingImagesR55
open EvenDTrialityVaryingSkewSourceR55 (wrap_square)

local instance overFiniteLimits (k : Type) [Field k] : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance


open GroupSchemeFixedPointActionR8 GeneralReductiveDLSourceR57
open EvenDOriginalDLVarietyR57 EvenDOriginalDLOrdinaryR57

private structure OrdinaryPacket {A : Type} [Group A] [Finite A]
    (N Hfull : Subgroup A) [N.Normal] (Actor : Subgroup (A ⧸ N))
    {S0 M0 : Type} [Group M0] [Finite M0]
    (upperCoord : N → S0) (lowerChar : Irr M0 → Irr (N.subgroupOf Hfull)) where
  raw : EvenDOriginalOrdinaryPreimageR48.RawSource N Hfull Actor
  varying : TrialityOriginalSkewSourceR50.SkewData raw.k N (N.subgroupOf Hfull)
  induction : (M0 → cyclotomicClosure) →ₗ[cyclotomicClosure] (S0 → cyclotomicClosure)
  support : SupportInput raw.C
  iso : IsomorphismTransportInput raw.C
  upper_match : ∀ n, HEq (varying.a n) (raw.eta n)
  lower_match : ∀ m, HEq (varying.b m) (raw.eta ⟨m.val.val, m.property⟩)
  ordinary : ∀ beta : Irr M0,
    FiniteBimoduleContractionR8.contract
      (eulerTrace raw.C (TrialityOriginalSkewSourceR50.comparisonData varying).target
        raw.ell (TrialityOriginalSkewSourceR50.comparisonData varying).targetAction)
      (lowerChar beta : _ → ℂ) = fun n => (induction beta.closureValue (upperCoord n) : ℂ)

private def rawWithOrdinary {A : Type} [Group A] [Finite A]
    (N Hfull : Subgroup A) [N.Normal] (Actor : Subgroup (A ⧸ N))
    {S0 M0 : Type} [Group M0] [Finite M0]
    (upperCoord : N → S0) (lowerChar : Irr M0 → Irr (N.subgroupOf Hfull))
    (k : Type)
    [sourceInstance0 : Field k]
    [sourceInstance1 : IsAlgClosed k]
    (U : Grp (Over (Spec (CommRingCat.of k))))
    (G : Grp (Over (Spec (CommRingCat.of k))))
    (J : Grp (Over (Spec (CommRingCat.of k))))
    (i : U ⟶ G)
    (H : Subgroup (lowerActor N Hfull Actor))
    [sourceInstance2 : H.Normal]
    (a : (lowerActor N Hfull Actor))
    (K : H →* Aut G)
    (sU : H → Aut U)
    (hsU : ∀ h, i ≫ (K h).hom = (sU h).hom ≫ i)
    (r : ℕ)
    (horder : orderOf (QuotientGroup.mk' H a) = r + 1)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H a) = ⊤)
    (psi : End G)
    (hpsi : ∀ h, (K h).hom ≫ psi = psi ≫ (K (conjugationAction H a h)).hom)
    (j : J ⟶ product G (r + 1))
    (hi : IsClosedImmersion (productMap i (r + 1)).hom.hom.left)
    [hj : IsClosedImmersion j.hom.hom.left]
    (hft : LocallyOfFiniteType (product G (r + 1)).X.hom)
    (hqc : QuasiCompact (product G (r + 1)).X.hom)
    (haff : IsAffine (product G (r + 1)).X.left)
    (hred : IsReduced (product G (r + 1)).X.left)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
    (Q : QuotientData k (product G (r + 1)) (product U (r + 1)) (productMap i (r + 1)))
    (T : QuotientData k (product G (r + 1)) J j)
    (step : product U (r + 1) ⟶ J)
    (hstep : productMap i (r + 1) ≫ skewEnd G (K (powerElement H a)) psi (r + 1) = step ≫ j)
    (hImage : (productMap i (r + 1) ≫
    skewEnd G (K (powerElement H a)) psi (r + 1)).hom.hom.left.ker = j.hom.hom.left.ker)
    (eta : N →* (base k ⟶ G.X))
    (F : End G)
    (hF : ∀ n, eta n ≫ F.hom.hom = eta n)
    (hpower : (psi ^ (r + 1) : End G) = F ≫ (K (powerElement H a)).hom)
    (hK : ∀ (h : H) n, eta n ≫ (K h).hom.hom.hom =
    eta (SkewLeviFiberProduct.action N (lowerActor N Hfull Actor) h n))
    (ha : ∀ n, eta n ≫ psi.hom.hom = eta (SkewLeviFiberProduct.action N (lowerActor N Hfull Actor) a n))
    (hNH : N.subgroupOf (lowerActor N Hfull Actor) ≤ H)
    (hiInner : ∀ m : (N ⊓ (lowerActor N Hfull Actor) : Subgroup A),
    (K (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH N (lowerActor N Hfull Actor) H hNH m)).hom.hom.hom =
      SchemeGroupTranslationsR8.translate k G
        (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N (lowerActor N Hfull Actor) m))
        (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N (lowerActor N Hfull Actor) m)))
    (p : ℕ)
    [sourceInstance4 : CharP k p]
    (hp : p.Prime)
    (C : PublishedCompactSupport k p)
    (hInt : IntegerTraceInput C)
    (ell : CoefficientPrime p)
    (V : TrialityOriginalSkewSourceR50.SkewData k N (N.subgroupOf Hfull))
    (Rop : (M0 → cyclotomicClosure) →ₗ[cyclotomicClosure] (S0 → cyclotomicClosure))
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hUpper : ∀ n, HEq (V.a n) (eta n))
    (hLower : ∀ m, HEq (V.b m) (eta ⟨m.val.val, m.property⟩))
    (hOrdinary : ∀ beta : Irr M0,
      FiniteBimoduleContractionR8.contract
        (eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData V).target
          ell (TrialityOriginalSkewSourceR50.comparisonData V).targetAction)
        (lowerChar beta : _ → ℂ) = fun n => (Rop beta.closureValue (upperCoord n) : ℂ)) :
    OrdinaryPacket N Hfull Actor upperCoord lowerChar :=
  { raw := {
      k := k
      sourceInstance0 := sourceInstance0
      sourceInstance1 := sourceInstance1
      U := U
      G := G
      J := J
      i := i
      H := H
      sourceInstance2 := sourceInstance2
      a := a
      K := K
      sU := sU
      hsU := hsU
      r := r
      horder := horder
      hgen := hgen
      psi := psi
      hpsi := hpsi
      j := j
      hi := hi
      hj := hj
      hft := hft
      hqc := hqc
      haff := haff
      hred := hred
      hQuotient := hQuotient
      hOrbit := hOrbit
      Q := Q
      T := T
      step := step
      hstep := hstep
      hImage := hImage
      eta := eta
      F := F
      hF := hF
      hpower := hpower
      hK := hK
      ha := ha
      hNH := hNH
      hiInner := hiInner
      p := p
      sourceInstance4 := sourceInstance4
      hp := hp
      C := C
      hInt := hInt
      ell := ell
    }
    varying := V
    induction := Rop
    support := hSupport
    iso := hIso
    upper_match := hUpper
    lower_match := hLower
    ordinary := hOrdinary }

private theorem normalizes_by_coordinates {k : Type} [Field k]
    {G U : Grp (Over (Spec (CommRingCat.of k)))} (i : U ⟶ G)
    {M L : Type} [Group M] [Group L] (e : M ≃* L)
    (pointM : M → (base k ⟶ G.X)) (pointL : L → (base k ⟶ G.X))
    (c : M → Aut U) (hp : ∀ m, pointL (e m) = pointM m)
    (hn : ∀ m, Normalizes k (i := i) (pointM m) (c m).hom) :
    ∀ z, Normalizes k (i := i) (pointL z) (c (e.symm z)).hom := by
  intro z
  have he := hp (e.symm z)
  rw [MulEquiv.apply_symm_apply] at he
  rw [he]
  exact hn (e.symm z)

variable (k : Type) [Field k] [IsAlgClosed k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  {S B X : Type} [Group S] [Finite S] [Group B] [Finite B] [Group X]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S) = a z m)
  (Gamma : Subgroup B) [Gamma.Normal] (chosen : B) (r : ℕ)
  (horder : orderOf (QuotientGroup.mk' Gamma chosen) = r + 1)
  (hspan : Gamma ⊔ Subgroup.zpowers chosen = ⊤)
  (l : M) (y : S) (e : S →* X) (he : Function.Injective e)
  (phi : MulAut S) (f : MulAut X)
  (hphi : ∀ v : S, e (phi v) = f (e v))
  (hnorm : CorrectedAutomorphismNormR6.orderedNorm f (e (l : S) * e y) (r + 1) = 1)
  (sigma F : End G) (eta : X →* (base k ⟶ G.X))
  (heta : ∀ x : X, eta (f x) = GroupSchemeFixedPointActionR8.pointEnd k sigma (eta x))
  (hetaInjective : Function.Injective eta)
  (hbase : sigma ^ (r + 1) = F)
  (hfixed : ∀ v : S, GroupSchemeFixedPointActionR8.pointEnd k F (eta (e v)) = eta (e v))
  (hactor : a chosen = MulAut.conj ((l : S) * y) * phi)
  (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z = 1)
  (graph : Gamma →* Aut G)
  (hpoint : ∀ (g : Gamma) (s : S),
    eta (e s) ≫ (graph g).hom.hom.hom = eta (e (a g.val s)))

local instance ambientFinite : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm

local notation "N0" => EvenDOriginalAmbientFibreR44.normal a
local notation "L0" => lower a M b hab
local notation "K0" => kernel a Gamma L0
local notation "points" => eta.comp e
local notation "psi0" => GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma
local notation "Kact" => EvenDOriginalLeviKernelR45.action a M b hab Gamma k G points graph hpoint
local notation "lift0" => fieldLift a M b hab chosen


attribute [local irreducible] GroupSchemeInnerEndR12.innerEnd

variable (hgraphField : ∀ g : Gamma,
    (graph g).hom ≫ (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma : End G) = (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma : End G) ≫ (graph (conjugationAction Gamma chosen g)).hom)
  (U J : Grp (Over (Spec (CommRingCat.of k)))) (i : U ⟶ G) [Mono i]
  (leviRadical : M → Aut U) (graphRadical : Gamma → Aut U)
  (hLevi : ∀ m : M, HomogeneousQuotientTranslationsR8.Normalizes k
    (i := i) ((eta.comp e) m.val) (leviRadical m).hom)
  (hGraph : ∀ g : Gamma, i ≫ (graph g).hom = (graphRadical g).hom ≫ i)
  (j : J ⟶ product G (r + 1))
  (hi : IsClosedImmersion (productMap i (r + 1)).hom.hom.left)
  [hj : IsClosedImmersion j.hom.hom.left]
  (hft : LocallyOfFiniteType (product G (r + 1)).X.hom)
  (hqc : QuasiCompact (product G (r + 1)).X.hom)
  (haff : IsAffine (product G (r + 1)).X.left)
  (hred : IsReduced (product G (r + 1)).X.left)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
  (Q : QuotientData k (product G (r + 1)) (product U (r + 1)) (productMap i (r + 1)))
  (T : QuotientData k (product G (r + 1)) J j)
  (step : product U (r + 1) ⟶ J)
  (hstep : productMap i (r + 1) ≫ skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G (eta.comp e) graph hpoint) (powerElement (E6O8OriginalKernelCoordinatesR44.kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab chosen))) (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma : End G) (r + 1) = step ≫ j)
  (hImage : (productMap i (r + 1) ≫ skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G (eta.comp e) graph hpoint) (powerElement (E6O8OriginalKernelCoordinatesR44.kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab chosen))) (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma : End G) (r + 1)).hom.hom.left.ker = j.hom.hom.left.ker)
  (p : ℕ) [CharP k p] (hp : p.Prime) (C : PublishedCompactSupport k p)
  (hInt : IntegerTraceInput C) (ell : CoefficientPrime p)


variable (hi0 : IsClosedImmersion i.hom.hom.left)
  (hft0 : LocallyOfFiniteType G.X.hom) (hqc0 : QuasiCompact G.X.hom)
  (haff0 : IsAffine G.X.left)
  (hImages : EvenDTrialityA1CubedImageSourceR55.AffineImageStatement k)

local notation "VD" => EvenDOriginalVaryingOperatorR55.varyingBase (k := k) (G := G) (M := M) (l := l) (y := y) (e := e) (sigma := sigma) (eta := eta) (U := U) (i := i) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages)
local notation "HP" => EvenDOriginalVaryingOperatorR55.original_power (k := k) (G := G) (M := M) (l := l) (y := y) (e := e) (phi := phi) (f := f) (r := r) (hphi := hphi) (hnorm := hnorm) (sigma := sigma) (F := F) (eta := eta) (heta := heta) (hbase := hbase)


variable (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)

variable {F0 : Type} [Field F0] [Fintype F0] [Algebra F0 k]
  [Algebra.IsAlgebraic F0 k]
  (E : ParabolicData (F := F0) (EvenDOriginalVaryingOperatorR55.varyingBase (k := k) (G := G) (M := M) (l := l) (y := y) (e := e) (sigma := sigma) (eta := eta) (U := U) (i := i) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages)) F hQuotient)
  (eUpper : S ≃* fixedPoints k F) (eLower : M ≃* fixedPoints k E.sigmaM)
  (hUpperPoint : ∀ s, (GroupSchemeFixedPointActionR8.inclusion k F) (eUpper s) = eta (e s))
  (hLowerPoint : ∀ m, lowerPoint (F := F0) (K := k) (EvenDOriginalVaryingOperatorR55.varyingBase (k := k) (G := G) (M := M) (l := l) (y := y) (e := e) (sigma := sigma) (eta := eta) (U := U) (i := i) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages)) F hQuotient E (eLower m) = eta (e (m : S)))

local instance lowerFinite : Finite (fixedPoints k E.sigmaM) := E.finiteLower

private def actualNormalizer (m : fixedPoints k E.sigmaM) : Aut U :=
  leviRadical (eLower.symm m)

private def actual_normalizes :=
  normalizes_by_coordinates (k := k) (G := G) (U := U)
    (M := M) (L := fixedPoints k E.sigmaM) i eLower
    (fun m : M => eta (e m.val))
    (show fixedPoints k E.sigmaM → (base k ⟶ G.X) from
      fun z => lowerPoint (F := F0) (K := k) VD F hQuotient E z)
    leviRadical hLowerPoint hLevi


private def actualVarying :=
  EvenDOriginalDLOperatorR57.varying (F := F0) (K := k) (N := N0) (L := (N0).subgroupOf L0)
    VD r F HP hQuotient hProduct E (actualNormalizer (leviRadical := leviRadical) (E := E) (eLower := eLower)) (actual_normalizes (hLevi := hLevi) (hLowerPoint := hLowerPoint) (E := E) (eLower := eLower))
    ((EvenDOriginalAmbientFibreR44.normalEquiv a).symm.trans eUpper) ((lowerNormalEquiv a M b hab).symm.trans eLower)

private def transportOperator {X Y X' Y' : Type}
    (eX : X ≃ X') (eY : Y ≃ Y')
    (R : (Y' → cyclotomicClosure) →ₗ[cyclotomicClosure] (X' → cyclotomicClosure)) :
    (Y → cyclotomicClosure) →ₗ[cyclotomicClosure] (X → cyclotomicClosure) where
  toFun f x := R (fun y => f (eY.symm y)) (eX x)
  map_add' f g := by
    funext x
    exact congrFun (R.map_add (fun y => f (eY.symm y)) (fun y => g (eY.symm y))) (eX x)
  map_smul' c f := by
    funext x
    exact congrFun (R.map_smul c (fun y => f (eY.symm y))) (eX x)

private def coordinateInduction (P : PublishedSource (F := F0) (K := k)) :
    (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure) :=
  transportOperator eUpper.toEquiv eLower.toEquiv
    (P.induction (originalModel (F := F0) (K := k) VD r F HP hQuotient E))


include hUpperPoint in
private theorem actual_upper (n : N0) : HEq (((actualVarying (k := k) (G := G) (a := a) (M := M) (b := b) (hab := hab) (l := l) (y := y) (e := e) (phi := phi) (f := f) (r := r) (hphi := hphi) (hnorm := hnorm) (sigma := sigma) (F := F) (eta := eta) (heta := heta) (hbase := hbase) (U := U) (i := i) (leviRadical := leviRadical) (hLevi := hLevi) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages) (hQuotient := hQuotient) (hProduct := hProduct) (E := E) (eUpper := eUpper) (eLower := eLower) (hLowerPoint := hLowerPoint))).a n) (normalPoints a k G points n) := by
  change HEq ((GroupSchemeFixedPointActionR8.inclusion k F)
    (eUpper ((EvenDOriginalAmbientFibreR44.normalEquiv a).symm n)))
      (eta (e ((EvenDOriginalAmbientFibreR44.normalEquiv a).symm n)))
  exact heq_of_eq (hUpperPoint _)

private theorem actual_lower (m : (N0).subgroupOf L0) :
    HEq (((actualVarying (k := k) (G := G) (a := a) (M := M) (b := b) (hab := hab) (l := l) (y := y) (e := e) (phi := phi) (f := f) (r := r) (hphi := hphi) (hnorm := hnorm) (sigma := sigma) (F := F) (eta := eta) (heta := heta) (hbase := hbase) (U := U) (i := i) (leviRadical := leviRadical) (hLevi := hLevi) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages) (hQuotient := hQuotient) (hProduct := hProduct) (E := E) (eUpper := eUpper) (eLower := eLower) (hLowerPoint := hLowerPoint))).b m) ((normalPoints a k G points) ⟨m.val.val, m.property⟩) := by
  change HEq (lowerPoint (F := F0) (K := k) VD F hQuotient E
    (eLower ((lowerNormalEquiv a M b hab).symm m)))
      (eta (e (((lowerNormalEquiv a M b hab).symm m : M) : S)))
  exact heq_of_eq (hLowerPoint _)

variable
  (hBackground : AlgebraicFppfBackgroundR56.Statement)
  (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
  (P : PublishedSource (F := F0) (K := k)) (hSource : ConstructionInput P)
  (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
  (hOrdinary : OrdinaryInput P C)

include hBackground hDescent hOrbit hSource hp hSupport hIso hOrdinary in
private theorem actual_ordinary (beta : Irr M) :
    FiniteBimoduleContractionR8.contract
      (eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData (actualVarying (k := k) (G := G) (a := a) (M := M) (b := b) (hab := hab) (l := l) (y := y) (e := e) (phi := phi) (f := f) (r := r) (hphi := hphi) (hnorm := hnorm) (sigma := sigma) (F := F) (eta := eta) (heta := heta) (hbase := hbase) (U := U) (i := i) (leviRadical := leviRadical) (hLevi := hLevi) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages) (hQuotient := hQuotient) (hProduct := hProduct) (E := E) (eUpper := eUpper) (eLower := eLower) (hLowerPoint := hLowerPoint))).target ell
        (TrialityOriginalSkewSourceR50.comparisonData (actualVarying (k := k) (G := G) (a := a) (M := M) (b := b) (hab := hab) (l := l) (y := y) (e := e) (phi := phi) (f := f) (r := r) (hphi := hphi) (hnorm := hnorm) (sigma := sigma) (F := F) (eta := eta) (heta := heta) (hbase := hbase) (U := U) (i := i) (leviRadical := leviRadical) (hLevi := hLevi) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages) (hQuotient := hQuotient) (hProduct := hProduct) (E := E) (eUpper := eUpper) (eLower := eLower) (hLowerPoint := hLowerPoint))).targetAction)
      (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta : _ → ℂ) =
        fun n => ((coordinateInduction (k := k) (G := G) (M := M) (l := l) (y := y) (e := e) (phi := phi) (f := f) (r := r) (hphi := hphi) (hnorm := hnorm) (sigma := sigma) (F := F) (eta := eta) (heta := heta) (hbase := hbase) (U := U) (i := i) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages) (hQuotient := hQuotient) (E := E) (eUpper := eUpper) (eLower := eLower) P) beta.closureValue ((EvenDOriginalAmbientFibreR44.normalEquiv a).symm n) : ℂ) := by
  funext n
  let eN := (EvenDOriginalAmbientFibreR44.normalEquiv a).symm.trans eUpper
  let eL := (lowerNormalEquiv a M b hab).symm.trans eLower
  have hv := EvenDOriginalDLOperatorR57.varying_ordinary (F := F0) (K := k)
    VD r F HP hQuotient hProduct E (actualNormalizer (leviRadical := leviRadical) (E := E) (eLower := eLower)) (actual_normalizes (hLevi := hLevi) (hLowerPoint := hLowerPoint) (E := E) (eLower := eLower)) eN eL
    hBackground hDescent hOrbit P hSource hp C hSupport hIso hOrdinary ell
    (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta) n
  have hb : (VirtualFiberProduct.pullbackIrr eL.symm
      (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta)).closureValue =
      fun m => beta.closureValue (eLower.symm m) := by
    funext m
    apply Subtype.ext
    simp only [Irr.closureValue_coe, VirtualFiberProduct.pullbackIrr_apply,
      EvenDOriginalVirtualMatchedR44.lowerCharacter, eL, MulEquiv.symm_trans_apply,
      MulEquiv.symm_symm, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rw [hb] at hv
  exact hv

include Gamma chosen horder hspan he hetaInjective hactor houter graph hpoint
  hgraphField J graphRadical hGraph j hi hj hft hqc haff hred hQuotient hOrbit
  Q T step hstep hImage p hp C hInt ell hLevi hfixed in
/-- The original raw, varying and derived ordinary data cross the lower-actor
normalization together; no equality to an earlier private package is assumed. -/
private def originalPackage :
    OrdinaryPacket N0 L0 ⊤ (EvenDOriginalAmbientFibreR44.normalEquiv a).symm
      (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab) := by
  obtain ⟨hfield, hpower, hnormal⟩ :=
    EvenDOriginalSchemeRawSourceR50.original_corrected_equations k G a M b hab
      Gamma chosen r horder l y e he phi f hphi hnorm sigma F eta heta
      hetaInjective hbase hfixed hactor houter graph hpoint
  have make := @rawWithOrdinary
    (S ⋊[a] B) inferInstance inferInstance N0 L0 inferInstance (⊤)
      S M inferInstance inferInstance (EvenDOriginalAmbientFibreR44.normalEquiv a).symm
      (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab)
  have hLower : lowerActor N0 L0 (⊤ : Subgroup ((S ⋊[a] B) ⧸ N0)) = L0 := by
    simp only [lowerActor, Subgroup.comap_top, inf_top_eq]
  rw [hLower] at make
  exact @make k inferInstance inferInstance U G J i K0 inferInstance lift0 Kact
    (radicalAction a M b hab Gamma k G points graph hpoint i
      leviRadical graphRadical hLevi hGraph)
    (original_radical_square a M b hab Gamma k G points graph hpoint i
      leviRadical graphRadical hLevi hGraph)
    r ((original_field_order a M b hab Gamma chosen).trans horder)
    (original_field_generator a M b hab Gamma chosen hspan) (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma)
    (original_field_covariance a M b hab Gamma k G points graph hpoint chosen
      (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma) hfield hgraphField) j hi hj hft hqc haff hred hQuotient hOrbit Q T
    step hstep hImage (normalPoints a k G points) F
    (fun n => hfixed ((EvenDOriginalAmbientFibreR44.normalEquiv a).symm n)) hpower
    (original_normal_covariance a M b hab Gamma k G points graph hpoint)
    hnormal (normal_intersection_le_kernel a M b hab Gamma)
    (original_intersection_inner a M b hab Gamma k G points graph hpoint)
    p inferInstance hp C hInt ell (actualVarying (k := k) (G := G) (a := a) (M := M) (b := b) (hab := hab) (l := l) (y := y) (e := e) (phi := phi) (f := f) (r := r) (hphi := hphi) (hnorm := hnorm) (sigma := sigma) (F := F) (eta := eta) (heta := heta) (hbase := hbase) (U := U) (i := i) (leviRadical := leviRadical) (hLevi := hLevi) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages) (hQuotient := hQuotient) (hProduct := hProduct) (E := E) (eUpper := eUpper) (eLower := eLower) (hLowerPoint := hLowerPoint)) (coordinateInduction (k := k) (G := G) (M := M) (l := l) (y := y) (e := e) (phi := phi) (f := f) (r := r) (hphi := hphi) (hnorm := hnorm) (sigma := sigma) (F := F) (eta := eta) (heta := heta) (hbase := hbase) (U := U) (i := i) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages) (hQuotient := hQuotient) (E := E) (eUpper := eUpper) (eLower := eLower) P) hSupport hIso
    (actual_upper (k := k) (G := G) (a := a) (M := M) (b := b) (hab := hab) (l := l) (y := y) (e := e) (phi := phi) (f := f) (r := r) (hphi := hphi) (hnorm := hnorm) (sigma := sigma) (F := F) (eta := eta) (heta := heta) (hbase := hbase) (U := U) (i := i) (leviRadical := leviRadical) (hLevi := hLevi) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages) (hQuotient := hQuotient) (hProduct := hProduct) (hUpperPoint := hUpperPoint) (E := E) (eUpper := eUpper) (eLower := eLower) (hLowerPoint := hLowerPoint))
    (actual_lower (k := k) (G := G) (a := a) (M := M) (b := b) (hab := hab) (l := l) (y := y) (e := e) (phi := phi) (f := f) (r := r) (hphi := hphi) (hnorm := hnorm) (sigma := sigma) (F := F) (eta := eta) (heta := heta) (hbase := hbase) (U := U) (i := i) (leviRadical := leviRadical) (hLevi := hLevi) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages) (hQuotient := hQuotient) (hProduct := hProduct) (E := E) (eUpper := eUpper) (eLower := eLower) (hLowerPoint := hLowerPoint))
    (actual_ordinary (k := k) (G := G) (a := a) (M := M) (b := b) (hab := hab) (l := l) (y := y) (e := e) (phi := phi) (f := f) (r := r) (hphi := hphi) (hnorm := hnorm) (sigma := sigma) (F := F) (eta := eta) (heta := heta) (hbase := hbase) (U := U) (i := i) (leviRadical := leviRadical) (hLevi := hLevi) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages) (hQuotient := hQuotient) (hProduct := hProduct) (hOrbit := hOrbit) (p := p) (hp := hp)
      (C := C) (ell := ell) (E := E) (eUpper := eUpper) (eLower := eLower) (hLowerPoint := hLowerPoint)
      (hBackground := hBackground) (hDescent := hDescent) (P := P)
      (hSource := hSource) (hSupport := hSupport) (hIso := hIso) (hOrdinary := hOrdinary))

attribute [local irreducible] originalPackage

set_option quotPrecheck false in
local notation "DP" => 
  (show OrdinaryPacket N0 L0 ⊤ (EvenDOriginalAmbientFibreR44.normalEquiv a).symm
    (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab) from
    originalPackage (k := k) (G := G) (a := a) (M := M) (b := b) (hab := hab) (Gamma := Gamma) (chosen := chosen) (r := r) (horder := horder) (hspan := hspan) (l := l) (y := y) (e := e) (he := he) (phi := phi) (f := f) (hphi := hphi) (hnorm := hnorm) (sigma := sigma) (F := F) (eta := eta) (heta := heta) (hetaInjective := hetaInjective) (hbase := hbase) (hfixed := hfixed) (hactor := hactor) (houter := houter) (graph := graph) (hpoint := hpoint) (hgraphField := hgraphField) (U := U) (J := J) (i := i) (leviRadical := leviRadical) (graphRadical := graphRadical) (hLevi := hLevi) (hGraph := hGraph) (j := j) (hi := hi) (hft := hft) (hqc := hqc) (haff := haff) (hred := hred) (hQuotient := hQuotient) (hOrbit := hOrbit) (Q := Q) (T := T) (step := step) (hstep := hstep) (hImage := hImage) (p := p) (hp := hp) (C := C) (hInt := hInt) (ell := ell) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages) (hProduct := hProduct) (E := E) (eUpper := eUpper) (eLower := eLower) (hUpperPoint := hUpperPoint) (hLowerPoint := hLowerPoint) (hBackground := hBackground) (hDescent := hDescent) (P := P) (hSource := hSource) (hSupport := hSupport) (hIso := hIso) (hOrdinary := hOrdinary))

set_option quotPrecheck false in
local notation "D0" => (DP).raw
set_option quotPrecheck false in
local notation "VR" => (DP).varying
set_option quotPrecheck false in
local notation "RI" => (DP).induction

variable (series : Set (Irr M))

/-- The literal radical comparison on the same abstract source and varying data. -/
private def radicalComparison
    (raw : EvenDOriginalOrdinaryPreimageR48.RawSource N0 L0 ⊤)
    (V : TrialityOriginalSkewSourceR50.SkewData raw.k N0 ((N0).subgroupOf L0)) : Prop :=
  ∀ beta ∈ series, ∃ shift : ℕ,
    FiniteBimoduleContractionR8.contract raw.normalTrace
      (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta : _ → ℂ) =
        fun n => (-1 : ℂ)^shift * FiniteBimoduleContractionR8.contract
          (eulerTrace raw.C
            (EvenDOriginalNormalOperatorsR50.varyingComparison N0 L0 ⊤ raw V).source
            raw.ell
            (EvenDOriginalNormalOperatorsR50.varyingComparison N0 L0 ⊤ raw V).sourceAction)
          (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta : _ → ℂ) n

include hLevi hfixed in
/-- The same original full-stabilizer conclusion, with the ordinary comparison
derived on the same published general-reductive source and coordinate induction. -/
theorem original_dl_full_stabilizer
  (hRadical : radicalComparison (a := a) (M := M) (b := b) (hab := hab) (series := series) D0 VR)
    (chi : Irr S) (sign : ℕ)
    (hUnique : ∃! beta : Irr M, beta ∈ series ∧
      ∀ n, chi n = ((-1 : cyclotomicClosure)^sign * RI beta.closureValue n : ℂ))
    (hStable : ∀ z beta, beta ∈ series →
      Irr.domainConjugate (b z) beta ∈ series)
    (hCovariance : ∀ z beta, beta ∈ series → ∀ n,
      RI (Irr.domainConjugate (b z) beta).closureValue n =
        RI beta.closureValue (a z n))
    (hGalois : ∀ beta, beta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) n,
      RI (fun m => tau (beta.closureValue m)) n = tau (RI beta.closureValue n))
    (hproper : M ≠ ⊤) (hcentre : Subgroup.center S = ⊥)
    (hchi : ∀ z n, chi (a z n) = chi n)
    (hfull : ∀ actor : fullAmbient chi, ∃ n : S, ∃ z : B,
      actor.val = MulAut.conj n * a z)
    (hBrauer : ∀ (H : Type) [Group H] [Finite H], BrauerRealisationInput H) :
    Nonempty (CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi)) := by
  have consume (input : EvenDOriginalOperatorGeometryR50.Input a M b hab series RI) :
      Nonempty (CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi)) := by
    obtain ⟨beta, hbeta, hsigned, hfields, P, hP⟩ :=
      EvenDOriginalOneGraphSelectedLeviR48.original_one_graph_selected_Levi
        a M b hab chi RI series sign hUnique hStable hCovariance hGalois
        (fun beta hb hs => Classical.choice
          (EvenDOriginalOperatorGeometryR50.source_for_selected
            a M b hab series RI input chi beta hb sign hs))
        hproper hcentre houter hchi hfull hBrauer
    exact ⟨P⟩
  apply consume
  exact {
    raw := D0
    varying := VR
    support := (DP).support
    iso := (DP).iso
    ordinary := fun beta _ => (DP).ordinary beta
    radical := hRadical }

end Feit.EvenDOriginalDLFullCallerR57
