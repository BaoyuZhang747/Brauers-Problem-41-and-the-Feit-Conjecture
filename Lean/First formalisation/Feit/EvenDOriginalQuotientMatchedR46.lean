import Feit.EvenDOriginalFieldQuotientR46
import Feit.E6ProperLeviConstructedFiberMatchedR43
import Mathlib.Data.Nat.Factorization.Basic

/-! Apply the quotient-skew construction to the ORIGINAL D4 toral/A1
lower subgroup. The normal, lower, field kernel, field lift and graph/
inner action all have their actual semidirect coordinates. Their quotient
order and generator, radical action, normal covariance, intersection-inner
identity and full centralizer identity are derived from the retained
original constructions. The SAME normal-only DL/BDR comparison is used.
The final realization is transported to the original S and chi.
Strict properness is deduced from the original D4 and toral/A1 two-parts:
12f for S and at most f for M. The published order formulas and actual
root-type identifications supply these numerical inputs.

Original scheme-image/quotient dictionaries and the precise published
normal comparison remain inputs. No full fiber action, matched pair,
full equivariance or scalar-kernel conclusion is supplied as a premise. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalQuotientMatchedR46
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientOrbitR8 CyclicQuotientActionExtension
open CyclicEndomorphismFixedR8 (product)
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open ClassicalCompactSupportInterfaceR8 CoprimeMultiplicitySourceGeometryR2
open E6O8OriginalKernelCoordinatesR44 EvenDOriginalLeviKernelR45
open EvenDOriginalLeviKernelIdentitiesR45 EvenDOriginalLeviKernelFieldR45
open EvenDOriginalFieldQuotientR46

variable {S B : Type} [Group S] [Group B] [Finite S] [Finite B]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S)=a z m)
  (Gamma : Subgroup B) [Gamma.Normal] (sigma : B) (r : ℕ)
  (hfieldOrder : orderOf (QuotientGroup.mk' Gamma sigma)=r+1)
  (hspan : Gamma ⊔ Subgroup.zpowers sigma=⊤)
  (k : Type) [Field k] [IsAlgClosed k]
local instance ambientFinite : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable {U G J : Grp (Over (Spec (CommRingCat.of k)))} (i : U ⟶ G) [Mono i]
  (e : S →* (base k ⟶ G.X)) (he : Function.Injective e)
  (graph : Gamma →* Aut G)
  (hpoint : ∀ (g : Gamma) (s : S), e s ≫ (graph g).hom.hom.hom=e (a g.val s))
  (psi F : End G)
  (hfield : ∀ s, e s ≫ psi.hom.hom=e (a sigma s))
  (hfixed : ∀ s, e s ≫ F.hom.hom=e s)
  (hroot : psi^(r+1)=F)
  (hgraphField : ∀ g : Gamma,
    (graph g).hom ≫ psi=psi ≫ (graph (conjugationAction Gamma sigma g)).hom)
  (leviRadical : M → Aut U) (graphRadical : Gamma → Aut U)
  (hLevi : ∀ m : M, HomogeneousQuotientTranslationsR8.Normalizes k
    (i:=i) (e m.val) (leviRadical m).hom)
  (hGraph : ∀ g : Gamma, i ≫ (graph g).hom=(graphRadical g).hom ≫ i)
  (hcentre : Subgroup.center S=⊥)
  (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z=1)

local notation "N" => EvenDOriginalAmbientFibreR44.normal a
local notation "L" => EvenDOriginalAmbientFibreR44.lower a M b hab
local notation "K0" => kernel a Gamma L
local notation "Kact" => EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint
local notation "lift" => fieldLift a M b hab sigma
local notation "sU" => EvenDOriginalLeviKernelR45.radicalAction a M b hab Gamma k G e graph hpoint i leviRadical graphRadical hLevi hGraph
local notation "hsU" => original_radical_square a M b hab Gamma k G e graph hpoint i leviRadical graphRadical hLevi hGraph
local notation "ho" => Eq.trans (original_field_order a M b hab Gamma sigma) hfieldOrder
local notation "hg" => original_field_generator a M b hab Gamma sigma hspan
local notation "hpsi" => original_field_covariance a M b hab Gamma k G e graph hpoint sigma psi hfield hgraphField
local notation "eta" => normalPoints a k G e

include he hfield hfixed hroot houter in
/-- Positive scheme root and original point covariance give the finite
field word's period using the original true complement. -/
theorem original_field_period : sigma^(r+1)=1 := by
  apply houter
  refine ⟨1,?_⟩
  apply MulEquiv.ext
  intro s
  simp only [map_one,MulAut.one_apply]
  apply he
  have hp := HomogeneousSkewOriginalPointCovarianceR8.power_point
    k G psi e a sigma hfield s (r+1)
  rw [hroot,hfixed] at hp
  simpa only [map_pow] using hp

include hfield in
theorem original_normal_field (n : N) :
    eta n ≫ psi.hom.hom=eta (SkewLeviFiberProduct.action N L lift n) := by
  obtain ⟨s,rfl⟩ := (EvenDOriginalAmbientFibreR44.normalEquiv a).surjective n
  change e s ≫ psi.hom.hom=
    e ((SemidirectProduct.inr sigma * SemidirectProduct.inl s *
      (SemidirectProduct.inr sigma)⁻¹ : S ⋊[a] B).left)
  simpa only [SemidirectProduct.mul_left,SemidirectProduct.mul_right,
    SemidirectProduct.left_inr,SemidirectProduct.right_inr,
    SemidirectProduct.left_inl,SemidirectProduct.right_inl,
    SemidirectProduct.inv_left,inv_one,map_one,mul_one,one_mul] using hfield s

local notation "hperiod" => original_field_period a sigma r k e he psi F hfield hfixed hroot houter
local notation "hpower" => original_scheme_power a M b hab Gamma k G e graph hpoint sigma (r+1) hperiod ho psi F hroot
local notation "hK" => original_normal_covariance a M b hab Gamma k G e graph hpoint
local notation "ha" => original_normal_field a M b hab sigma k e psi hfield
local notation "hNH" => normal_intersection_le_kernel a M b hab Gamma
local notation "hiInner" => original_intersection_inner a M b hab Gamma k G e graph hpoint
local notation "hCH" => centralizer_le_kernel a M b hab Gamma hcentre houter
local notation "hzero" => original_whole_centralizer_identity a M b hab Gamma k G e graph hpoint hcentre houter
local notation "inc" => productMap i (r+1)
local notation "Phi" => skewEnd G (Kact (powerElement K0 lift)) psi (r+1)
variable (j : J ⟶ product G (r+1))
  (hi : IsClosedImmersion (productMap i (r+1)).hom.hom.left)
  [hj : IsClosedImmersion j.hom.hom.left]
  (hft : LocallyOfFiniteType (product G (r+1)).X.hom)
  (hqc : QuasiCompact (product G (r+1)).X.hom)
  (haff : IsAffine (product G (r+1)).X.left)
  (hred : IsReduced (product G (r+1)).X.left)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
  (Q : QuotientData k (product G (r+1)) (product U (r+1)) (productMap i (r+1)))
  (T : QuotientData k (product G (r+1)) J j)
  (step : product U (r+1) ⟶ J) (hstep : (productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) psi (r+1))=step ≫ j)
  (hImage : ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) psi (r+1))).hom.hom.left.ker=j.hom.hom.left.ker)
local notation "W" => intersectionQuotient k inc j hi hj hft hqc haff hQuotient
local notation "orbit" => canonicalOrbit k inc j hi hj hft hqc haff hQuotient Q T
local notation "horbit" => canonicalOrbit_square k inc j hi hj hft hqc haff hQuotient Q T
local notation "X" => HomogeneousLangGeometryR8.geometry k inc j hi hj hft hqc haff hred hQuotient hOrbit Q T Phi step hstep
local notation "hF" => (fun n : N => hfixed (MulEquiv.symm (EvenDOriginalAmbientFibreR44.normalEquiv a) n))
local notation "normalAct" => ProperLeviRegularFiberActionR41.normalAction k i N L K0 lift Kact sU hsU r ho hg psi hpsi j Q T W orbit horbit step hstep hImage eta F hF hpower ha hNH hiInner

include he hpoint hfield hfixed hroot hgraphField hLevi hGraph hfieldOrder hspan hcentre houter

theorem original_toral_A1_matched
    (p : ℕ) [CharP k p] (hp : p.Prime)
    (C : PublishedCompactSupport k p) (hInt : IntegerTraceInput C) (ell : CoefficientPrime p)
    (f : ℕ) (hf : 0<f)
    (hS2 : (Nat.card S).factorization 2=12*f)
    (hM2 : (Nat.card M).factorization 2≤f)
    (chi : Irr S) (hchi : ∀ z s, chi (a z s)=chi s)
    (R : (Subgroup.subgroupOf N L → cyclotomicClosure) →ₗ[cyclotomicClosure] (N → cyclotomicClosure))
    (series : Set (Irr (Subgroup.subgroupOf N L))) (s d : ℕ)
    (hSigned : ∃! theta : Irr (Subgroup.subgroupOf N L), theta ∈ series ∧
      ∀ n, EvenDOriginalVirtualMatchedR44.upper a chi n=
        ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ))
    (hseries : ∀ (z : L) (theta : Irr (Subgroup.subgroupOf N L)), theta ∈ series →
      Irr.domainConjugate (conjugationAction (Subgroup.subgroupOf N L) z) theta ∈ series)
    (hCovariance : ∀ (z : L) (theta : Irr (Subgroup.subgroupOf N L)), theta ∈ series → ∀ n : N,
      R (Irr.domainConjugate (conjugationAction (Subgroup.subgroupOf N L) z) theta).closureValue n=
        R theta.closureValue (conjugationAction N z.val n))
    (hGalois : ∀ (theta : Irr (Subgroup.subgroupOf N L)), theta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : N),
        R (fun m => tau (theta.closureValue m)) n=tau (R theta.closureValue n))
    (hComparison : ∀ (theta : Irr (Subgroup.subgroupOf N L)), theta ∈ series →
      FiniteBimoduleContractionR8.contract
        (fun x : N × Subgroup.subgroupOf N L => eulerTrace C X ell normalAct
          (x.1,intersectionEquiv N L x.2)) (theta : _ → ℂ)=
        fun n => (-1 : ℂ)^d * (R theta.closureValue n : ℂ))
    (hBrauer : ∀ (V : Type) [Group V] [Finite V], BrauerRealisationInput V) :
    ∃ theta : Irr (Subgroup.subgroupOf N L), theta ∈ series ∧
      ∃ P : CyclotomicMatchedPairRealization S chi.realization
        ((conjugationImage N).map
          (MulAut.congr (EvenDOriginalAmbientFibreR44.normalEquiv a).symm).toMonoidHom),
        P.pair.alpha.field=theta.field := by
  have hM : M≠⊤ := by
    intro heq
    have hcard : Nat.card M=Nat.card S := by rw [heq,Subgroup.card_top]
    have hbound : 12*f≤f := by simpa only [hcard,hS2] using hM2
    omega
  have hC : VirtualDiagonalCentralizer.centralizer N ≤ L := by
    rw [EvenDOriginalVirtualMatchedR44.centralizer_eq_bot a hcentre houter]
    exact bot_le
  obtain ⟨theta,ht,htrace,D,hD⟩ :=
    E6ProperLeviConstructedFiberMatchedR43.exists_original_realization
      k i N L K0 lift Kact sU hsU r ho hg psi hpsi j hi hft hqc haff hred
      hQuotient hOrbit Q T step hstep hImage eta F hF hpower hK ha hNH hiInner hCH hzero
      p hp C hInt ell (EvenDOriginalAmbientFibreR44.supplement a M b hab)
      (EvenDOriginalAmbientFibreR44.proper a M b hab hM) hC
      (EvenDOriginalVirtualMatchedR44.upper a chi)
      (EvenDOriginalVirtualMatchedR44.upper_invariant a chi hchi)
      R series s d hSigned hseries hCovariance hGalois hComparison hBrauer
  refine ⟨theta,ht,D.originalCoordinates
    (EvenDOriginalAmbientFibreR44.normalEquiv a).symm chi.realization _ ?_ rfl,?_⟩
  · intro n
    simp only [Irr.realization_character,EvenDOriginalVirtualMatchedR44.upper,VirtualFiberProduct.pullbackIrr_apply]
  · simpa only [CyclotomicMatchedPairRealization.originalCoordinates_alpha] using hD

end Feit.EvenDOriginalQuotientMatchedR46
