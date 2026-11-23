import Feit.EvenDConstructedPreimageGeometryR44

/-! Exact raw one-graph geometry on the ACTUAL inverse image in the same
common fibre. This copies the retained R44 geometric producer's primitive
inputs and invokes that producer. It contains no virtual, coefficient-one,
matched or extension field. Its role is the original Case2 middle label's
second term; the subsequent 4 minus3 caller constructs both terms internally.
Source packaging earns no independent mathematical credit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalPreimageSourceR48
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientOrbitR8 CyclicQuotientActionExtension
open CyclicEndomorphismFixedR8 (product)
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open ClassicalCompactSupportInterfaceR8 CoprimeMultiplicitySourceGeometryR2
open EvenDOriginalFibreRestrictionR43 EvenDTrialityCommonFibreR43


local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

structure Source {A : Type} [Group A] [Finite A]
    (N Hfull : Subgroup A) [N.Normal] (Actor : Subgroup (A ⧸ N))
    (chi : Irr N) (theta : Irr (N.subgroupOf Hfull)) where
  k : Type
  [sourceInstance0 : Field k]
  [sourceInstance1 : IsAlgClosed k]
  U : Grp (Over (Spec (CommRingCat.of k)))
  G : Grp (Over (Spec (CommRingCat.of k)))
  J : Grp (Over (Spec (CommRingCat.of k)))
  i : U ⟶ G
  H : Subgroup (lowerActor N Hfull Actor)
  [sourceInstance2 : H.Normal]
  a : (lowerActor N Hfull Actor)
  K : H →* Aut G
  sU : H → Aut U
  hsU : ∀ h, i ≫ (K h).hom = (sU h).hom ≫ i
  r : ℕ
  horder : orderOf (QuotientGroup.mk' H a) = r + 1
  hgen : Subgroup.zpowers (QuotientGroup.mk' H a) = ⊤
  psi : End G
  hpsi : ∀ h, (K h).hom ≫ psi = psi ≫ (K (conjugationAction H a h)).hom
  j : J ⟶ product G (r + 1)
  hi : IsClosedImmersion (productMap i (r + 1)).hom.hom.left
  [hj : IsClosedImmersion j.hom.hom.left]
  hft : LocallyOfFiniteType (product G (r + 1)).X.hom
  hqc : QuasiCompact (product G (r + 1)).X.hom
  haff : IsAffine (product G (r + 1)).X.left
  hred : IsReduced (product G (r + 1)).X.left
  hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k
  hOrbit : ReducedOrbitImmersionInputR8.Statement k
  Q : QuotientData k (product G (r + 1)) (product U (r + 1)) (productMap i (r + 1))
  T : QuotientData k (product G (r + 1)) J j
  step : product U (r + 1) ⟶ J
  hstep : productMap i (r + 1) ≫ skewEnd G (K (powerElement H a)) psi (r + 1) = step ≫ j
  hImage : (productMap i (r + 1) ≫
    skewEnd G (K (powerElement H a)) psi (r + 1)).hom.hom.left.ker = j.hom.hom.left.ker
  eta : N →* (base k ⟶ G.X)
  F : End G
  hF : ∀ n, eta n ≫ F.hom.hom = eta n
  hpower : (psi ^ (r + 1) : End G) = F ≫ (K (powerElement H a)).hom
  hK : ∀ (h : H) n, eta n ≫ (K h).hom.hom.hom =
    eta (SkewLeviFiberProduct.action N (lowerActor N Hfull Actor) h n)
  ha : ∀ n, eta n ≫ psi.hom.hom = eta (SkewLeviFiberProduct.action N (lowerActor N Hfull Actor) a n)
  hNH : N.subgroupOf (lowerActor N Hfull Actor) ≤ H
  hiInner : ∀ m : (N ⊓ (lowerActor N Hfull Actor) : Subgroup A),
    (K (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH N (lowerActor N Hfull Actor) H hNH m)).hom.hom.hom =
      SchemeGroupTranslationsR8.translate k G
        (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N (lowerActor N Hfull Actor) m))
        (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N (lowerActor N Hfull Actor) m))
  p : ℕ
  [sourceInstance4 : CharP k p]
  hp : p.Prime
  C : PublishedCompactSupport k p
  hInt : IntegerTraceInput C
  ell : CoefficientPrime p
  s : ℕ
  hComparison : FiniteBimoduleContractionR8.contract
      (fun x : N × N.subgroupOf Hfull => eulerTrace C (HomogeneousLangGeometryR8.geometry k (productMap i (r + 1)) j hi hj hft hqc haff hred
  hQuotient hOrbit Q T (skewEnd G (K (powerElement H a)) psi (r + 1)) step hstep) ell (ProperLeviRegularFiberActionR41.normalAction k i N (lowerActor N Hfull Actor) H a K sU hsU
  r horder hgen psi hpsi j Q T (intersectionQuotient k (productMap i (r + 1)) j hi hj hft hqc haff hQuotient) (canonicalOrbit k (productMap i (r + 1)) j hi hj hft hqc haff hQuotient Q T) (canonicalOrbit_square k (productMap i (r + 1)) j hi hj hft hqc haff hQuotient Q T) step hstep hImage eta F hF hpower ha hNH hiInner)
        (x.1, intersectionEquiv N (lowerActor N Hfull Actor) ((lowerNormalEquiv N Hfull Actor).symm x.2)))
      (theta : _ → ℂ) = fun n => (-1 : ℂ)^s * chi n

attribute [instance] Source.sourceInstance0 Source.sourceInstance1 Source.sourceInstance2 Source.hj Source.sourceInstance4

namespace Source
variable {A : Type} [Group A] [Finite A] {N Hfull : Subgroup A} [N.Normal]
  {Actor : Subgroup (A ⧸ N)} {chi : Irr N} {theta : Irr (N.subgroupOf Hfull)}

/-- The selected normal characters are parameters of the raw source,
so the produced virtual uses precisely the same original constituent. -/
theorem exists_virtual (P : Source N Hfull Actor chi theta) :
    ∃ v : VirtualCharacter (preimageActor N Hfull Actor),
      (∀ d, VirtualCharacter.character v d ∈ theta.field) ∧
      characterInnerProduct
        (fun x : N × N.subgroupOf Hfull => VirtualCharacter.character v
          (intoSubgroup N Hfull (preimageActor N Hfull Actor)
            (normal_le_preimageActor N Hfull Actor) x))
        (fun x => chi x.1 * star (theta x.2))=1 := by
  exact EvenDConstructedPreimageGeometryR44.exists_geometric_character
    P.k P.i N Hfull Actor P.H P.a
    P.K P.sU P.hsU P.r P.horder P.hgen P.psi
    P.hpsi P.j P.hi P.hft P.hqc P.haff P.hred
    P.hQuotient P.hOrbit P.Q P.T P.step P.hstep P.hImage
    P.eta P.F P.hF P.hpower P.hK P.ha P.hNH
    P.hiInner P.p P.hp P.C P.hInt P.ell chi
    theta P.s P.hComparison

end Source
end Feit.EvenDOriginalPreimageSourceR48
