import Feit.EvenDOriginalPreimageSourceR48
import Feit.ExceptionalProperLeviSignedSelectionR33

/-! The actual preimage geometry BEFORE its normal comparison is selected.
The primitive record is an exact projection of the retained R48 Source:
it omits only the sign and signed-chi contraction. Ordinary normal DL
comparison and the same unique signed preimage feed the already checked
R33 selection theorem, then construct the exact Source for that character.
This closes a native interface link; it does not construct the original
D-group, chosen Levi, rational lift or BDR source applicability. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalOrdinaryPreimageR48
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

structure RawSource {A : Type} [Group A] [Finite A]
    (N Hfull : Subgroup A) [N.Normal] (Actor : Subgroup (A ⧸ N)) where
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

attribute [instance] RawSource.sourceInstance0 RawSource.sourceInstance1 RawSource.sourceInstance2 RawSource.hj RawSource.sourceInstance4

namespace RawSource
variable {A : Type} [Group A] [Finite A]
  {N Hfull : Subgroup A} [N.Normal] {Actor : Subgroup (A ⧸ N)}

/-- The same literal normal fibre trace as in Source.hComparison. -/
def normalTrace (D : RawSource N Hfull Actor) : N × N.subgroupOf Hfull → ℂ :=
  (fun x : N × N.subgroupOf Hfull => eulerTrace D.C (HomogeneousLangGeometryR8.geometry D.k (productMap D.i (D.r + 1)) D.j D.hi D.hj D.hft D.hqc D.haff D.hred
  D.hQuotient D.hOrbit D.Q D.T (skewEnd D.G (D.K (powerElement D.H D.a)) D.psi (D.r + 1)) D.step D.hstep) D.ell (ProperLeviRegularFiberActionR41.normalAction D.k D.i N (lowerActor N Hfull Actor) D.H D.a D.K D.sU D.hsU
  D.r D.horder D.hgen D.psi D.hpsi D.j D.Q D.T (intersectionQuotient D.k (productMap D.i (D.r + 1)) D.j D.hi D.hj D.hft D.hqc D.haff D.hQuotient) (canonicalOrbit D.k (productMap D.i (D.r + 1)) D.j D.hi D.hj D.hft D.hqc D.haff D.hQuotient D.Q D.T) (canonicalOrbit_square D.k (productMap D.i (D.r + 1)) D.j D.hi D.hj D.hft D.hqc D.haff D.hQuotient D.Q D.T) D.step D.hstep D.hImage D.eta D.F D.hF D.hpower D.ha D.hNH D.hiInner)
        (x.1, intersectionEquiv N (lowerActor N Hfull Actor) ((lowerNormalEquiv N Hfull Actor).symm x.2)))

/-- Internal constructor; its contraction is derived from ordinary comparison below. -/
def sourceOfContraction (D : RawSource N Hfull Actor)
    (chi : Irr N) (theta : Irr (N.subgroupOf Hfull)) (sgn : ℕ)
    (hcontract : FiniteBimoduleContractionR8.contract D.normalTrace (theta : _ → ℂ) =
      fun n => (-1 : ℂ)^sgn * chi n) :
    EvenDOriginalPreimageSourceR48.Source N Hfull Actor chi theta where
  k := D.k
  sourceInstance0 := D.sourceInstance0
  sourceInstance1 := D.sourceInstance1
  U := D.U
  G := D.G
  J := D.J
  i := D.i
  H := D.H
  sourceInstance2 := D.sourceInstance2
  a := D.a
  K := D.K
  sU := D.sU
  hsU := D.hsU
  r := D.r
  horder := D.horder
  hgen := D.hgen
  psi := D.psi
  hpsi := D.hpsi
  j := D.j
  hi := D.hi
  hj := D.hj
  hft := D.hft
  hqc := D.hqc
  haff := D.haff
  hred := D.hred
  hQuotient := D.hQuotient
  hOrbit := D.hOrbit
  Q := D.Q
  T := D.T
  step := D.step
  hstep := D.hstep
  hImage := D.hImage
  eta := D.eta
  F := D.F
  hF := D.hF
  hpower := D.hpower
  hK := D.hK
  ha := D.ha
  hNH := D.hNH
  hiInner := D.hiInner
  p := D.p
  sourceInstance4 := D.sourceInstance4
  hp := D.hp
  C := D.C
  hInt := D.hInt
  ell := D.ell
  s := sgn
  hComparison := hcontract

/-- The selected ordinary preimage supplies a genuine source on the SAME actor,
normal trace and lower character. No signed-chi contraction is an input. -/
theorem exists_selected_source (D : RawSource N Hfull Actor)
    (R : (N.subgroupOf Hfull → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (N → cyclotomicClosure))
    (series : Set (Irr (N.subgroupOf Hfull))) (chi : Irr N) (s d : ℕ)
    (hSigned : ∃! theta : Irr (N.subgroupOf Hfull), theta ∈ series ∧
      ∀ n, chi n = ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ))
    (hinv : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (hseries : ∀ (h : Hfull) (theta : Irr (N.subgroupOf Hfull)), theta ∈ series →
      Irr.domainConjugate (conjugationAction (N.subgroupOf Hfull) h) theta ∈ series)
    (hCovariance : ∀ (h : Hfull) (theta : Irr (N.subgroupOf Hfull)), theta ∈ series → ∀ n : N,
      R (Irr.domainConjugate (conjugationAction (N.subgroupOf Hfull) h) theta).closureValue n =
        R theta.closureValue (conjugationAction N h.val n))
    (hGalois : ∀ (theta : Irr (N.subgroupOf Hfull)), theta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : N),
        R (fun m => tau (theta.closureValue m)) n = tau (R theta.closureValue n))
    (hOrdinaryComparison : ∀ (theta : Irr (N.subgroupOf Hfull)), theta ∈ series →
      FiniteBimoduleContractionR8.contract D.normalTrace (theta : _ → ℂ) =
        fun n => (-1 : ℂ)^d * (R theta.closureValue n : ℂ)) :
    ∃ theta : Irr (N.subgroupOf Hfull), theta ∈ series ∧
      (∀ n, chi n = ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ)) ∧
      chi.field ≤ theta.field ∧
      (∀ h : Hfull, ∀ m : N.subgroupOf Hfull,
        theta (conjugationAction (N.subgroupOf Hfull) h m) = theta m) ∧
      Nonempty (EvenDOriginalPreimageSourceR48.Source N Hfull Actor chi theta) := by
  obtain ⟨theta,ht,hsigned,hfield,hinvariant,hcontract⟩ :=
    ExceptionalProperLeviSignedSelectionR33.exists_selected_lower N Hfull
      R series chi s d hSigned hinv hseries hCovariance hGalois D.normalTrace hOrdinaryComparison
  exact ⟨theta,ht,hsigned,hfield,hinvariant,⟨D.sourceOfContraction chi theta (s+d) hcontract⟩⟩

#check normalTrace
#check sourceOfContraction
#check exists_selected_source
end RawSource
end Feit.EvenDOriginalOrdinaryPreimageR48
