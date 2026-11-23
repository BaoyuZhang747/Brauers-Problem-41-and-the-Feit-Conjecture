import Feit.EvenDOriginalQuotientMatchedR46
import Feit.EvenDConstructedPreimageGeometryR44

/-! Keep the original A3 toral/A1 virtual character BEFORE the matched-pair
conclusion, for the later common-fibre 3 minus 2 join. The literal original
kernel action and quotient skew Lang geometry construct the full action;
the SAME normal-only comparison then selects the lower character and proves
coefficient one. No virtual character or coefficient-one premise is given.
The full-stabilizer preimage identification remains a separate original
application, and no complement in the full lower stabilizer is assumed. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalQuotientVirtualR46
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

local notation "hperiod" => EvenDOriginalQuotientMatchedR46.original_field_period a sigma r k e he psi F hfield hfixed hroot houter
local notation "hpower" => original_scheme_power a M b hab Gamma k G e graph hpoint sigma (r+1) hperiod ho psi F hroot
local notation "hK" => original_normal_covariance a M b hab Gamma k G e graph hpoint
local notation "ha" => EvenDOriginalQuotientMatchedR46.original_normal_field a M b hab sigma k e psi hfield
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

local notation "act" => ProperLeviRegularFiberActionR41.restrictedAction k i N L K0 lift Kact sU hsU r ho hg psi hpsi j Q T W orbit horbit step hstep hImage eta F hF hpower hK ha L le_rfl

include he hpoint hfield hfixed hroot hgraphField hLevi hGraph hfieldOrder hspan hcentre houter

/-- Actual coefficient-one virtual character on the original branch fibre,
with the selected same-series lower character and its invariant field. -/
theorem original_toral_A1_virtual
    (p : ℕ) [CharP k p] (hp : p.Prime)
    (C : PublishedCompactSupport k p) (hInt : IntegerTraceInput C) (ell : CoefficientPrime p)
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
    : ∃ theta : Irr (Subgroup.subgroupOf N L), theta ∈ series ∧
      (∀ n, EvenDOriginalVirtualMatchedR44.upper a chi n=
        ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ)) ∧
      (EvenDOriginalVirtualMatchedR44.upper a chi).field ≤ theta.field ∧
      (∀ z : L, ∀ m : Subgroup.subgroupOf N L,
        theta (conjugationAction (Subgroup.subgroupOf N L) z m)=theta m) ∧
      ∃ v : VirtualCharacter (VirtualDiagonalCentralizer.Ambient N L),
        (∀ z, VirtualCharacter.character v z ∈ theta.field) ∧
        characterInnerProduct
          (fun x : N × Subgroup.subgroupOf N L => VirtualCharacter.character v
            (VirtualDiagonalCentralizer.normalProductInclusion N L x))
          (fun x => EvenDOriginalVirtualMatchedR44.upper a chi x.1 * star (theta x.2))=1 := by
  have htrace (x : N × Subgroup.subgroupOf N L) :
      eulerTrace C X ell act (VirtualDiagonalCentralizer.normalProductInclusion N L x)=
      eulerTrace C X ell normalAct (x.1,intersectionEquiv N L x.2) := by
    have hprod : VirtualDiagonalCentralizer.normalProductInclusion N L x=
        OddDualityFiberGeometryR2.normalInclusion N L (x.1,intersectionEquiv N L x.2) := by
      apply Subtype.ext
      rfl
    have heq := ProperLeviRegularFiberActionR41.normal_restriction k i N L K0 lift Kact sU hsU
      r ho hg psi hpsi j Q T W orbit horbit step hstep hImage eta F hF hpower hK ha
      hNH hiInner L le_rfl (x.1,intersectionEquiv N L x.2)
    rw [hprod]
    exact congrArg (fun f : Aut (X).obj => eulerTrace C X ell (MonoidHom.id _) f) heq
  have hcompare : ∀ theta : Irr (Subgroup.subgroupOf N L), theta ∈ series →
      FiniteBimoduleContractionR8.contract
        (fun x => eulerTrace C X ell act
          (VirtualDiagonalCentralizer.normalProductInclusion N L x)) (theta : _ → ℂ)=
        fun n => (-1 : ℂ)^d * (R theta.closureValue n : ℂ) := by
    intro theta ht
    simp_rw [htrace]
    exact hComparison theta ht
  obtain ⟨theta,ht,hsigned,hfields,hinv,hcontract⟩ :=
    ExceptionalProperLeviSignedSelectionR33.exists_selected_lower
      N L R series (EvenDOriginalVirtualMatchedR44.upper a chi) s d hSigned
      (EvenDOriginalVirtualMatchedR44.upper_invariant a chi hchi)
      hseries hCovariance hGalois
      (fun x => eulerTrace C X ell act
        (VirtualDiagonalCentralizer.normalProductInclusion N L x)) hcompare
  let v : VirtualCharacter (VirtualDiagonalCentralizer.Ambient N L) :=
    ((-1 : ℤ)^(s+d)) • F4EqualCohomologyR35.omega C X ell act
  have hvalues (z : VirtualDiagonalCentralizer.Ambient N L) :
      VirtualCharacter.character v z=(-1 : ℂ)^(s+d) * eulerTrace C X ell act z := by
    simp only [v,VirtualCharacter.character_zsmul,Pi.smul_apply,zsmul_eq_mul,
      Int.cast_pow,Int.cast_neg,Int.cast_one,F4EqualCohomologyR35.omega_values]
  refine ⟨theta,ht,hsigned,hfields,hinv,v,?_,?_⟩
  · intro z
    rw [hvalues]
    obtain ⟨n,hn⟩ := hInt inferInstance hp inferInstance X ell
      (VirtualDiagonalCentralizer.Ambient N L) act z
    rw [hn]
    exact theta.field.mul_mem
      (theta.field.pow_mem (theta.field.neg_mem theta.field.one_mem) (s+d))
      (theta.field.intCast_mem n)
  · letI : Fintype (N × Subgroup.subgroupOf N L) := Fintype.ofFinite _
    rw [characterInnerProduct_comm]
    simp only [hvalues]
    rw [characterInnerProduct_const_mul_right,
      ← FiniteBimoduleContractionR8.pairing_conjugate,hcontract]
    have hs : (fun n : N => (-1 : ℂ)^(s+d) * EvenDOriginalVirtualMatchedR44.upper a chi n)=
        VirtualCharacter.character
          (Finsupp.single (EvenDOriginalVirtualMatchedR44.upper a chi) ((-1 : ℤ)^(s+d))) := by
      rw [VirtualCharacter.character_single]
      simp only [Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [hs,VirtualCharacter.coefficient_eq_pairing]
    simp only [Finsupp.single_eq_same,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [← mul_pow]
    norm_num

end Feit.EvenDOriginalQuotientVirtualR46
