import Feit.TrialityToralOriginalCoprimeR44
import Feit.TrialityCoprimeOriginalTransportR45

/-! Original toral T2 on the manuscript's Am and Um. The SAME corrected
cyclic root constructs the ambient/lower equivalences; the actual raw
cohomology projector and tensor feed the ordinary determinant constructor.
The resulting SAME ordinary pair is transported to the canonical preimages
with one common quotient line, exactly the LocalCommonReturn required by
the original T5 join. Neither an extension pair nor its return is an input.

The original corrected-root/source geometry and the normal-only signed DL
comparison remain precise source obligations. This does not identify the
split complementary factor with the possibly nonsplit three-primary U3. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical BigOperators IsMulCommutative
namespace Feit.TrialityToralOriginalLocalPairR45
open CharacterExtensions TrialityCoprimeOriginalComplementR45
open TrialityCoprimeOriginalTransportR45 VirtualFiberProduct
open AlgebraicSchemeActionR8 HomogeneousQuotientTranslationsR8
open CyclicEndomorphismFixedR8 (product)
open CyclicQuotientActionExtension SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open ClassicalCompactSupportInterfaceR8 EvenDOriginalRawActorR44
open EvenDTrialityA2FieldsR44 (line line_apply)

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal] (E : Subgroup (A ⧸ N))
  (hcover : N ⊔ H=⊤) (u : actualUpper N E) (huH : (u : A)∈H)
  (m : ℕ) (hperiod : u^m=1) (horder : orderOf (preimageMap N E u)=m)
  (hgen : Subgroup.zpowers (preimageMap N E u)=⊤)
  [IsMulCommutative (actualTorus N H E)]
  (b : complement N E u →* MulAut (actualTorus N H E))
  (hab : ∀ c t, (b c t : actualNormal N E)=action N E u c t)

variable (k : Type) [Field k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

variable {G V : Grp (Over (Spec (CommRingCat.of k)))}
  (i : V ⟶ G) [Mono i] [Mono i.hom.hom]
  (D : Subgroup (complement N E u)) [D.Normal] (a : complement N E u)
  (K : D →* Aut G) (sV : D → Aut V)
  (hsV : ∀ h, i ≫ (K h).hom=(sV h).hom ≫ i) (r : ℕ)
  (horderD : orderOf (QuotientGroup.mk' D a)=r+1)
  (hgenD : Subgroup.zpowers (QuotientGroup.mk' D a)=⊤)
  (psi : End G)
  (hpsi : ∀ h, (K h).hom ≫ psi=psi ≫ (K (conjugationAction D a h)).hom)
  (eS : actualNormal N E →* (base k ⟶ G.X))
  (eT : actualTorus N H E →* (base k ⟶ G.X))
  (hKS : ∀ (h : D) n, eS n ≫ (K h).hom.hom.hom=eS (action N E u h n))
  (hKT : ∀ (h : D) t, eT t ≫ (K h).hom.hom.hom=eT (b h t))
  (haS : ∀ n, eS n ≫ psi.hom.hom=eS (action N E u a n))
  (haT : ∀ t, eT t ≫ psi.hom.hom=eT (b a t))
  (F : End G)
  (hFS : ∀ n, eS n ≫ F.hom.hom=eS n)
  (hFT : ∀ t, eT t ≫ F.hom.hom=eT t)
  (hpower : (psi^(r+1) : End G)=F ≫ (K (powerElement D a)).hom)
  (v : actualTorus N H E →* Aut V)
  (hv : ∀ t, Normalizes k (i:=i) (eT t) (v t).hom)

local notation "inc" => productMap i (r+1)
local notation "Phi" => skewEnd G (K (powerElement D a)) psi (r+1)
local notation "eST" => HomogeneousSkewOriginalPointCovarianceR8.tuple k r G psi eS
local notation "eTT" => HomogeneousSkewOriginalPointCovarianceR8.tuple k r G psi eT
local notation "hfixS" => HomogeneousSkewOriginalSemidirectR8.tuple_fixed k D a K r psi eS F hFS hpower
local notation "hfixT" => HomogeneousSkewOriginalSemidirectR8.tuple_fixed k D a K r psi eT F hFT hpower
local notation "normal" => F4RawLangActionR35.normalAction k inc Phi eST eTT
  (torusRadicalAction k a r b v) (torus_tuple_normalizes k i a r psi b eT haT v hv) hfixS hfixT

variable
  (hft : LocallyOfFiniteType
    (pullback (F4RawLangActionR35.langMap k
      (skewEnd G (K (powerElement D a)) psi (r+1)))
      (productMap i (r+1)).hom.hom).hom)
  (hqc : QuasiCompact
    (pullback (F4RawLangActionR35.langMap k
      (skewEnd G (K (powerElement D a)) psi (r+1)))
      (productMap i (r+1)).hom.hom).hom)
  (hdiag : IsClosedImmersion (pullback.diagonal
    (pullback (F4RawLangActionR35.langMap k
      (skewEnd G (K (powerElement D a)) psi (r+1)))
      (productMap i (r+1)).hom.hom).hom))

local notation "X" => EvenDRawTorusGeometryR44.geometry k inc Phi hft hqc hdiag

variable {p : ℕ} (C : PublishedCompactSupport k p) (ell : CoefficientPrime p)
  (eta : actualTorus N H E →* ℂˣ)
  (heta : ∀ c : complement N E u, ∀ t : actualTorus N H E, eta (b c t)=eta t)

local instance torusFintype : Fintype (actualTorus N H E) := Fintype.ofFinite _

local instance rawFinite : Finite ((actualNormal N E) ⋊[action N E u] (complement N E u)) :=
  Finite.of_equiv ((actualNormal N E) × complement N E u) SemidirectProduct.equivProd.symm

include hsV horderD hgenD hpsi hKS hKT haS haT heta hab huH hperiod horder hgen in
theorem original_toral_local_pair
    [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hInt : IntegerTraceInput C)
    (chi : Irr N) (theta : Irr (N.subgroupOf H))
    (hline : ∀ t : actualTorus N H E, line eta t=theta (torusOriginal N H E t))
    (epsilon : ℤ) (hepsilon : epsilon*epsilon=1)
    (hDL : ∀ n : actualNormal N E,
      (Nat.card (actualTorus N H E) : ℂ)⁻¹ * ∑ t : actualTorus N H E,
        line eta t * eulerTrace C X ell normal (n,t) =
      (epsilon : ℂ)*normalCharacter N chi (actualUpper N E) (le_quotientPreimage N E) n)
    (hBrauer : ∀ (J : Type) [Group J] [Finite J], BrauerRealisationInput J) :
    ∃ Xm : OnPreimage N chi E,
    ∃ Ym : OnPreimage (N.subgroupOf H) theta
        (E.comap (commonQuotientEquiv N H hcover).toMonoidHom),
      CyclicJoining.LocalCommonReturn N (N.subgroupOf H) chi theta
        (commonQuotientEquiv N H hcover) E Xm Ym := by
  let chi0 := normalCharacter N chi (actualUpper N E) (le_quotientPreimage N E)
  obtain ⟨X0,Y0,hr⟩ := TrialityToralOriginalCoprimeR44.original_coprime_pair
    (k:=k) (i:=i) (H:=D) (a:=a) (K:=K) (sU:=sV) (hsU:=hsV)
    (r:=r) (horder:=horderD) (hgen:=hgenD) (psi:=psi) (hpsi:=hpsi)
    (T:=actualTorus N H E) (phiS:=action N E u) (phiT:=b)
    (eS:=eS) (eT:=eT) (hKS:=hKS) (hKT:=hKT) (haS:=haS) (haT:=haT)
    (F:=F) (hFS:=hFS) (hFT:=hFT) (hpower:=hpower) (v:=v) (hv:=hv)
    (hft:=hft) (hqc:=hqc) (hdiag:=hdiag) (C:=C) (ell:=ell)
    (eta:=eta) (heta:=heta) (hp:=hp) (hInt:=hInt) (hab:=hab)
    (chi:=chi0) (epsilon:=epsilon) (hepsilon:=hepsilon) (hDL:=hDL) (hBrauer:=hBrauer)
  have hfield : (line eta).field=theta.field := by
    have he : line eta=pullbackIrr (torusOriginal N H E) theta := by
      ext t
      simpa only [pullbackIrr_apply] using hline t
    rw [he,VirtualCentralizer.pullbackIrr_field]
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
    have hh' : Y0.val ⟨SemidirectProduct.inl t.val,t.property⟩=line eta t := by
      simpa only [EvenDOriginalVirtualMatchedR44.lowerCharacter,pullbackIrr_apply,
        MulEquiv.symm_apply_apply,hn] using hh
    exact hh'.trans (hline t)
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

end Feit.TrialityToralOriginalLocalPairR45
