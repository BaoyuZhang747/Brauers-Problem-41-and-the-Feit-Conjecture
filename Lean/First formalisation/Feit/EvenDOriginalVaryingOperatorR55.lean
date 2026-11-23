import Feit.EvenDOriginalRawOperatorApplicationR54
import Feit.EvenDTrialityVaryingSkewSourceR55

/-! The original operator caller now constructs its varying image geometry
from the SAME G/U/i and selected corrected endomorphism. The actual scheme
power follows from the original norm. Normal and Levi-point actions and the
original-U normalizer are constructed, not supplied as a SkewData outcome.
Only the fourteen actual quotient/locus fields remain, indexed by these
same choices. The ordinary DL and normal-radical/BDR comparisons remain
explicit INTERNAL obligations; this does not prove them from SkewData alone.
No whole-family population or new cited input is asserted. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalVaryingOperatorR55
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

section PairedConstructor
open EvenDOriginalFibreRestrictionR43
/-- The literal RawSource constructor paired with its same-field varying data
BEFORE any lower-actor normalization. Only internal assembly uses this helper. -/
private def rawWithVarying {A : Type} [Group A] [Finite A]
    (N Hfull : Subgroup A) [N.Normal] (Actor : Subgroup (A ⧸ N))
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
    (V : TrialityOriginalSkewSourceR50.SkewData k N (N.subgroupOf Hfull)) :
    Σ raw : EvenDOriginalOrdinaryPreimageR48.RawSource N Hfull Actor,
      TrialityOriginalSkewSourceR50.SkewData raw.k N (N.subgroupOf Hfull) :=
  ⟨{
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
  }, V⟩
end PairedConstructor

section Geometry
variable {k : Type} [Field k]
/-- Actual quotient/locus data on the chosen varying images only.
All point maps, fixedness and radical normalizers are derived below. -/
structure VaryingGeometry (D : Data k) (r : ℕ) (F : End D.G)
    (hpower : D.psi ^ (r+1) = F) where
  hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k
  Q : ∀d,QuotientData k D.G ((fun d : Fin (r+1) => (image D d.val).J) d) ((fun d : Fin (r+1) => (image D d.val).j) d)
  R0 : QuotientData k D.G (image D (r+1)).J (image D (r+1)).j
  QG : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>D.G)) (∏ᶜ (fun d : Fin (r+1) => (image D d.val).J)) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j))
  RG : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>D.G)) (∏ᶜ (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J)) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j))
  P : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>D.G)) (pullback (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j))) (pullback.fst (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j)) ≫ (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)))
  S : QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>D.G)) (∏ᶜ fun d=>pullback ((fun d : Fin (r+1) => (image D d.val).j) d) ((targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) d))
    (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (fun d=>pullback ((fun d : Fin (r+1) => (image D d.val).j) d) ((targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) d))
      (fun d=>pullback.fst ((fun d : Fin (r+1) => (image D d.val).j) d) ((targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) d) ≫ (fun d : Fin (r+1) => (image D d.val).j) d))
  hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k
  hXft : LocallyOfFiniteType (locus k QG RG (groupMap k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) ((fun _ : Fin (r+1)=>D.G)) (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi)) (groupMap k (Fin (r+1)) (fun d : Fin (r+1) => (image D d.val).J) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (predecessor r) (subgroupStep k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (transition D r) (fun d : Fin r => transition D d.val))) (inclusion_square k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (fun d : Fin (r+1) => (image D d.val).J) ((fun _ : Fin (r+1)=>D.G)) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (fun d : Fin (r+1) => (image D d.val).j) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi) (subgroupStep k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (transition D r) (fun d : Fin r => transition D d.val)) (step_square k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j (Iso.refl D.G) D.psi (transition D r) (fun d : Fin r => transition D d.val) (wrap_square D r) (fun d : Fin r => transition_square D d.val)))
        (HomogeneousQuotientIntersectionMapR8.orbit k (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)) (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j)) QG RG P)).hom
  hXqc : QuasiCompact (locus k QG RG (groupMap k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) ((fun _ : Fin (r+1)=>D.G)) (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi)) (groupMap k (Fin (r+1)) (fun d : Fin (r+1) => (image D d.val).J) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (predecessor r) (subgroupStep k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (transition D r) (fun d : Fin r => transition D d.val))) (inclusion_square k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (fun d : Fin (r+1) => (image D d.val).J) ((fun _ : Fin (r+1)=>D.G)) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (fun d : Fin (r+1) => (image D d.val).j) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi) (subgroupStep k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (transition D r) (fun d : Fin r => transition D d.val)) (step_square k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j (Iso.refl D.G) D.psi (transition D r) (fun d : Fin r => transition D d.val) (wrap_square D r) (fun d : Fin r => transition_square D d.val)))
        (HomogeneousQuotientIntersectionMapR8.orbit k (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)) (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j)) QG RG P)).hom
  hXd : IsClosedImmersion (pullback.diagonal (locus k QG RG (groupMap k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) ((fun _ : Fin (r+1)=>D.G)) (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi)) (groupMap k (Fin (r+1)) (fun d : Fin (r+1) => (image D d.val).J) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (predecessor r) (subgroupStep k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (transition D r) (fun d : Fin r => transition D d.val))) (inclusion_square k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (fun d : Fin (r+1) => (image D d.val).J) ((fun _ : Fin (r+1)=>D.G)) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (fun d : Fin (r+1) => (image D d.val).j) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi) (subgroupStep k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (transition D r) (fun d : Fin r => transition D d.val)) (step_square k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j (Iso.refl D.G) D.psi (transition D r) (fun d : Fin r => transition D d.val) (wrap_square D r) (fun d : Fin r => transition_square D d.val)))
        (HomogeneousQuotientIntersectionMapR8.orbit k (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)) (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j)) QG RG P)).hom)
  hYft : LocallyOfFiniteType (locus k (Q 0) R0 F (image D (r+1)).step (target_square D (r+1) F hpower) (initialOrbit k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed D.hft D.hqc D.haff hQuotient Q R0)).hom
  hYqc : QuasiCompact (locus k (Q 0) R0 F (image D (r+1)).step (target_square D (r+1) F hpower) (initialOrbit k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed D.hft D.hqc D.haff hQuotient Q R0)).hom
  hYd : IsClosedImmersion (pullback.diagonal (locus k (Q 0) R0 F (image D (r+1)).step (target_square D (r+1) F hpower) (initialOrbit k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed D.hft D.hqc D.haff hQuotient Q R0)).hom)


end Geometry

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

local notation "N0" => normal a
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

/-- The original inclusion and SAME corrected endomorphism, with primitive
base-group finite-type/affine data made explicit. -/
def varyingBase : Data k where
  U := U
  G := G
  i := i
  psi := GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma
  hi := hi0
  hft := hft0
  hqc := hqc0
  haff := haff0
  hImage := hImages

include phi f hphi hnorm heta hbase in
/-- The exact period is derived from the original selected norm. -/
theorem original_power :
    (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma) ^ (r+1) = F :=
  (EvenDOriginalSchemeRootR50.original_corrected_scheme_root k G M l y e
    phi f (r+1) hphi hnorm sigma F eta heta hbase).1

local notation "VD" => varyingBase (k := k) (G := G) (M := M) (l := l) (y := y) (e := e) (sigma := sigma) (eta := eta) (U := U) (i := i) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages)
local notation "HP" => original_power (k := k) (G := G) (M := M) (l := l) (y := y) (e := e) (phi := phi) (f := f) (r := r) (hphi := hphi) (hnorm := hnorm) (sigma := sigma) (F := F) (eta := eta) (heta := heta) (hbase := hbase)

include hLevi hfixed in
/-- All normal/Levi point maps and U-normalizers use the literal original
normal equivalences, then all positive-image actions are derived. -/
def original_varying
    (E : VaryingGeometry VD r F HP) :
    TrialityOriginalSkewSourceR50.SkewData k N0 ((N0).subgroupOf L0) := by
  let data : EvenDTrialityVaryingSkewSourceR55.Input VD r F HP
      N0 ((N0).subgroupOf L0) := {
    hQuotient := E.hQuotient
    Q := E.Q
    R0 := E.R0
    QG := E.QG
    RG := E.RG
    P := E.P
    S := E.S
    hProduct := E.hProduct
    hXft := E.hXft
    hXqc := E.hXqc
    hXd := E.hXd
    hYft := E.hYft
    hYqc := E.hYqc
    hYd := E.hYd
    a := normalPoints a k G (eta.comp e)
    b := (eta.comp e).comp (M.subtype.comp (lowerNormalEquiv a M b hab).symm.toMonoidHom)
    ha := fun n => hfixed ((normalEquiv a).symm n)
    hb := fun m => hfixed ((lowerNormalEquiv a M b hab).symm m : M)
    cU := fun m => leviRadical ((lowerNormalEquiv a M b hab).symm m)
    hcU := fun m => hLevi ((lowerNormalEquiv a M b hab).symm m) }
  exact EvenDTrialityVaryingSkewSourceR55.toSkewData data

local notation "V0" E => original_varying (k := k) (G := G) (a := a) (M := M) (b := b) (hab := hab) (l := l) (y := y) (e := e) (phi := phi) (f := f) (r := r) (hphi := hphi) (hnorm := hnorm) (sigma := sigma) (F := F) (eta := eta) (heta := heta) (hbase := hbase) (hfixed := hfixed) (U := U) (i := i) (leviRadical := leviRadical) (hLevi := hLevi) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages) E


include Gamma chosen horder hspan he hetaInjective hactor houter graph hpoint
  hgraphField J graphRadical hGraph j hi hj hft hqc haff hred hQuotient hOrbit
  Q T step hstep hImage p hp C hInt ell hLevi hfixed in
/-- The original equations and SAME varying data cross the lower-actor cast
together. This is construction, not a supplied RawSource/SkewData pair. -/
private def originalPair (E : VaryingGeometry VD r F HP) :
    Σ raw : EvenDOriginalOrdinaryPreimageR48.RawSource N0 L0 ⊤,
      TrialityOriginalSkewSourceR50.SkewData raw.k N0 ((N0).subgroupOf L0) := by
  obtain ⟨hfield, hpower, hnormal⟩ :=
    EvenDOriginalSchemeRawSourceR50.original_corrected_equations k G a M b hab
      Gamma chosen r horder l y e he phi f hphi hnorm sigma F eta heta
      hetaInjective hbase hfixed hactor houter graph hpoint
  have make := @rawWithVarying
    (S ⋊[a] B) inferInstance inferInstance N0 L0 inferInstance (⊤)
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
    (fun n => hfixed ((normalEquiv a).symm n)) hpower
    (original_normal_covariance a M b hab Gamma k G points graph hpoint)
    hnormal (normal_intersection_le_kernel a M b hab Gamma)
    (original_intersection_inner a M b hab Gamma k G points graph hpoint)
    p inferInstance hp C hInt ell (V0 E)

attribute [local irreducible] originalPair

set_option quotPrecheck false in
local notation "DP" E => 
  (show (Σ raw : EvenDOriginalOrdinaryPreimageR48.RawSource N0 L0 ⊤,
    TrialityOriginalSkewSourceR50.SkewData raw.k N0 ((N0).subgroupOf L0)) from
    originalPair (k := k) (G := G) (a := a) (M := M) (b := b) (hab := hab) (Gamma := Gamma) (chosen := chosen) (r := r) (horder := horder) (hspan := hspan) (l := l) (y := y) (e := e) (he := he) (phi := phi) (f := f) (hphi := hphi) (hnorm := hnorm) (sigma := sigma) (F := F) (eta := eta) (heta := heta) (hetaInjective := hetaInjective) (hbase := hbase) (hfixed := hfixed) (hactor := hactor) (houter := houter) (graph := graph) (hpoint := hpoint) (hgraphField := hgraphField) (U := U) (J := J) (i := i) (leviRadical := leviRadical) (graphRadical := graphRadical) (hLevi := hLevi) (hGraph := hGraph) (j := j) (hi := hi) (hft := hft) (hqc := hqc) (haff := haff) (hred := hred) (hQuotient := hQuotient) (hOrbit := hOrbit) (Q := Q) (T := T) (step := step) (hstep := hstep) (hImage := hImage) (p := p) (hp := hp) (C := C) (hInt := hInt) (ell := ell) (hi0 := hi0) (hft0 := hft0) (hqc0 := hqc0) (haff0 := haff0) (hImages := hImages) E)

set_option quotPrecheck false in
local notation "D0" E => (DP E).1
set_option quotPrecheck false in
local notation "VR" E => (DP E).2

variable
  (series : Set (Irr M))
  (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))


/-- The literal ordinary comparison, abstracted only to avoid repeatedly
elaborating dependent trace types on the large constructed source. -/
private def ordinaryComparison
    (raw : EvenDOriginalOrdinaryPreimageR48.RawSource N0 L0 ⊤)
    (V : TrialityOriginalSkewSourceR50.SkewData raw.k N0 ((N0).subgroupOf L0)) : Prop :=
  ∀ beta ∈ series,
    FiniteBimoduleContractionR8.contract
      (eulerTrace raw.C
        (EvenDOriginalNormalOperatorsR50.varyingComparison N0 L0 ⊤ raw V).target
        raw.ell
        (EvenDOriginalNormalOperatorsR50.varyingComparison N0 L0 ⊤ raw V).targetAction)
      (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta : _ → ℂ) =
        fun n => (R beta.closureValue ((normalEquiv a).symm n) : ℂ)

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
/-- The same original full-stabilizer conclusion, with the varying source
constructed internally from primitive same-model geometry. -/
theorem original_varying_full_stabilizer
  (E : VaryingGeometry VD r F HP)
  (hSupport : SupportInput (D0 E).C) (hIso : IsomorphismTransportInput (D0 E).C)
  (hOrdinary : ordinaryComparison (a := a) (M := M) (b := b) (hab := hab) (series := series) (R := R) (D0 E) (VR E))
  (hRadical : radicalComparison (a := a) (M := M) (b := b) (hab := hab) (series := series) (D0 E) (VR E))
    (chi : Irr S) (sign : ℕ)
    (hUnique : ∃! beta : Irr M, beta ∈ series ∧
      ∀ n, chi n = ((-1 : cyclotomicClosure)^sign * R beta.closureValue n : ℂ))
    (hStable : ∀ z beta, beta ∈ series →
      Irr.domainConjugate (b z) beta ∈ series)
    (hCovariance : ∀ z beta, beta ∈ series → ∀ n,
      R (Irr.domainConjugate (b z) beta).closureValue n =
        R beta.closureValue (a z n))
    (hGalois : ∀ beta, beta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) n,
      R (fun m => tau (beta.closureValue m)) n = tau (R beta.closureValue n))
    (hproper : M ≠ ⊤) (hcentre : Subgroup.center S = ⊥)
    (hchi : ∀ z n, chi (a z n) = chi n)
    (hfull : ∀ actor : fullAmbient chi, ∃ n : S, ∃ z : B,
      actor.val = MulAut.conj n * a z)
    (hBrauer : ∀ (H : Type) [Group H] [Finite H], BrauerRealisationInput H) :
    Nonempty (CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi)) := by
  have consume (input : EvenDOriginalOperatorGeometryR50.Input a M b hab series R) :
      Nonempty (CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi)) := by
    obtain ⟨beta, hbeta, hsigned, hfields, P, hP⟩ :=
      EvenDOriginalOneGraphSelectedLeviR48.original_one_graph_selected_Levi
        a M b hab chi R series sign hUnique hStable hCovariance hGalois
        (fun beta hb hs => Classical.choice
          (EvenDOriginalOperatorGeometryR50.source_for_selected
            a M b hab series R input chi beta hb sign hs))
        hproper hcentre houter hchi hfull hBrauer
    exact ⟨P⟩
  apply consume
  exact {
    raw := D0 E
    varying := VR E
    support := hSupport
    iso := hIso
    ordinary := hOrdinary
    radical := hRadical }

end Feit.EvenDOriginalVaryingOperatorR55
