import Feit.TrialityFiniteLeviOriginalPairR47
import Feit.TrialityCoprimeOriginalLowerR47
import Feit.TrialityCoprimeOriginalTransportR45
import Feit.EvenDOriginalVirtualMatchedR44

/-! Original triality T2 for any Levi character: the same corrected root
supplies the canonical lower action. The finite-Levi compact-support action
and its normal-only signed DL comparison produce the local common-return
pair on the literal original Am/Um preimages. Neither a virtual character,
common-return pair, lower action nor torus linearity is an input. The
three-primary factor is not replaced by this split complement. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityFiniteLeviOriginalLocalR48
open CharacterExtensions VirtualFiberProduct
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalTransportR45
open TrialityCoprimeOriginalLowerR47 ClassicalCompactSupportInterfaceR8

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal] (E : Subgroup (A ⧸ N))
  (hcover : N ⊔ H=⊤) (u : actualUpper N E) (huH : (u : A)∈H)
  (m : ℕ) (hperiod : u^m=1) (horder : orderOf (preimageMap N E u)=m)
  (hgen : Subgroup.zpowers (preimageMap N E u)=⊤)

local notation "a" => action N E u
local notation "b" => lowerAction N H E u huH
local notation "hab" => lowerAction_val N H E u huH
local notation "M" => actualTorus N H E
local notation "Raw" => (actualNormal N E) ⋊[a] (complement N E u)
local notation "RN" => EvenDOriginalAmbientFibreR44.normal a
local notation "RH" => EvenDOriginalAmbientFibreR44.lower a M b hab

local instance rawFinite : Finite Raw :=
  Finite.of_equiv ((actualNormal N E) × complement N E u) SemidirectProduct.equivProd.symm
local instance rawCyclic : IsCyclic (Raw ⧸ RN) :=
  (EvenDOriginalAmbientFibreR44.quotientEquiv a).isCyclic.mpr inferInstance

variable {k : Type} [Field k] {p : ℕ}
  (C : PublishedCompactSupport k p) (X : Geometry k) (ell : CoefficientPrime p)
  (geom : VirtualDiagonalCentralizer.Ambient RN RH →* CategoryTheory.Aut X.obj)
  (s : ℕ) (chi : Irr N) (theta : Irr (N.subgroupOf H))

local notation "chi0" => normalCharacter N chi (actualUpper N E) (le_quotientPreimage N E)
local notation "theta0" => pullbackIrr (torusOriginal N H E) theta
local notation "chiR" => EvenDOriginalVirtualMatchedR44.upper a chi0
local notation "thetaR" => EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab theta0

@[irreducible] def LocalConclusion : Prop :=
    ∃ Xm : OnPreimage N chi E,
    ∃ Ym : OnPreimage (N.subgroupOf H) theta
        (E.comap (commonQuotientEquiv N H hcover).toMonoidHom),
      CyclicJoining.LocalCommonReturn N (N.subgroupOf H) chi theta
        (commonQuotientEquiv N H hcover) E Xm Ym

#check LocalConclusion

/-- Precise finite-Levi source data; no virtual, pairing or extension outcome. -/
structure Source where
  cohomology : PublishedCompactSupport k p
  variety : Geometry k
  prime : CoefficientPrime p
  action : VirtualDiagonalCentralizer.Ambient RN RH →* CategoryTheory.Aut variety.obj
  sign : ℕ
  char_prime : p.Prime
  integerTrace : IntegerTraceInput cohomology
  upperInvariant : ∀ z n, chi0 (a z n)=chi0 n
  lowerInvariant : ∀ z t, theta0 (b z t)=theta0 t
  fields : chi.field ≤ theta.field
  normalDL : FiniteBimoduleContractionR8.contract
    (fun x => eulerTrace cohomology variety prime action
      (VirtualDiagonalCentralizer.normalProductInclusion RN RH x))
    (thetaR : _ → ℂ) = fun n => (-1 : ℂ)^sign * chiR n
  brauer : ∀ (J : Type) [Group J] [Finite J], BrauerRealisationInput J

#check Source

include huH hperiod horder hgen in
/-- The finite-Levi construction gives the SAME pair used in cyclic joining. -/
theorem original_local_pair_from_compact_support
    [IsAlgClosed k] [CharP k p]
    (D : Source (N := N) (H := H) (E := E) (u := u) (huH := huH)
      (k := k) (p := p) (chi := chi) (theta := theta)) :
    LocalConclusion N H E hcover chi theta := by
  let C := D.cohomology
  let X := D.variety
  let ell := D.prime
  let geom := D.action
  let s := D.sign
  have hp := D.char_prime
  have hInt := D.integerTrace
  have hchi := D.upperInvariant
  have htheta := D.lowerInvariant
  have hfields := D.fields
  have hcontract := D.normalDL
  have hBrauer := D.brauer
  unfold LocalConclusion
  have hfield : (thetaR).field=theta.field := by
    simp only [EvenDOriginalVirtualMatchedR44.lowerCharacter,
      VirtualCentralizer.pullbackIrr_field]
  have hf : (chiR).field ≤ (thetaR).field := by
    simpa only [EvenDOriginalVirtualMatchedR44.upper,
      EvenDOriginalVirtualMatchedR44.lowerCharacter,VirtualCentralizer.pullbackIrr_field,
      normalCharacter_field] using hfields
  obtain ⟨X0,Y0,hr⟩ := TrialityFiniteLeviOriginalPairR47.original_pair_from_compact_support
    C X ell RN RH geom s hp hInt
    (EvenDOriginalAmbientFibreR44.supplement a M b hab) chiR thetaR
    (EvenDOriginalVirtualMatchedR44.upper_invariant a chi0 hchi)
    (EvenDOriginalVirtualMatchedR44.lower_invariant a M b hab theta0 htheta)
    hf hcontract hBrauer
  have hx (n : actualNormal N E) : X0.val (SemidirectProduct.inl n)=chi0 n := by
    have hh := X0.property (EvenDOriginalAmbientFibreR44.normalEquiv (action N E u) n)
    have hn : ((EvenDOriginalAmbientFibreR44.normalEquiv (action N E u) n :
        EvenDOriginalAmbientFibreR44.normal (action N E u)) :
        (actualNormal N E) ⋊[action N E u] (complement N E u))=SemidirectProduct.inl n := rfl
    simpa only [EvenDOriginalVirtualMatchedR44.upper,pullbackIrr_apply,
      MulEquiv.symm_apply_apply,hn] using hh
  have hy (t : actualTorus N H E) :
      Y0.val ⟨SemidirectProduct.inl t.val,t.property⟩=theta (torusOriginal N H E t) := by
    have hh := Y0.property (EvenDOriginalAmbientFibreR44.lowerNormalEquiv
      (action N E u) (actualTorus N H E) b hab t)
    have hn : (EvenDOriginalAmbientFibreR44.lowerNormalEquiv
        (action N E u) (actualTorus N H E) b hab t).val=
        ⟨SemidirectProduct.inl t.val,t.property⟩ := rfl
    simpa only [EvenDOriginalVirtualMatchedR44.lowerCharacter,pullbackIrr_apply,
      MulEquiv.symm_apply_apply,hn] using hh
  have hret : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure theta.field tau →
      ∃ lam : complement N E u →* ℂˣ,
        (∀ x, (tau (X0.val.closureValue x) : ℂ)=(lam x.right : ℂ)*X0 x) ∧
        (∀ y, (tau (Y0.val.closureValue y) : ℂ)=(lam y.val.right : ℂ)*Y0 y) := by
    intro tau hfix
    obtain ⟨lam,hu,hl⟩ := hr tau (by rwa [hfield])
    let lamC := lam.comp (EvenDOriginalAmbientFibreR44.quotientEquiv (action N E u)).symm.toMonoidHom
    have hcoord (x : (actualNormal N E) ⋊[action N E u] (complement N E u)) :
        lamC x.right = lam (QuotientGroup.mk' (EvenDOriginalAmbientFibreR44.normal (action N E u)) x) := by
      dsimp only [lamC,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom]
      apply congrArg lam
      apply (EvenDOriginalAmbientFibreR44.quotientEquiv (action N E u)).injective
      rw [MulEquiv.apply_symm_apply,EvenDOriginalAmbientFibreR44.quotientEquiv_mk]
    refine ⟨lamC,?_,?_⟩
    · intro x
      rw [hcoord]
      exact hu x
    · intro y
      rw [hcoord]
      exact hl y
  obtain ⟨Xm,Ym,_,_,_,_,hlocal⟩ := same_pair_on_original_preimages
    N H E hcover u huH m hperiod horder hgen b hab chi theta X0.val Y0.val hx hy hret
  exact ⟨Xm,Ym,hlocal⟩

#check original_local_pair_from_compact_support

end Feit.TrialityFiniteLeviOriginalLocalR48
