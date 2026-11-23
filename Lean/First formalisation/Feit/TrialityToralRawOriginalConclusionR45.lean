import Feit.TrialityToralOriginalLocalPairR45
import Feit.TrialityTorusOriginalConclusionR44

/-! Direct original toral T2-to-T5 application. The raw corrected-root
cohomology and normal signed-DL inputs construct the canonical complementary
pair. The SAME chi, original theta, DL operator and rational inverter then
feed the retained odd-primary construction and canonical join. Neither a
local extension pair nor a common-return statement is a premise. The odd
primary preimage is kept in its genuine possibly nonsplit form. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical BigOperators IsMulCommutative
namespace Feit.TrialityToralRawOriginalConclusionR45
open CharacterExtensions TrialityCoprimeOriginalComplementR45
open TrialityCoprimeOriginalTransportR45 VirtualFiberProduct
open AlgebraicSchemeActionR8 HomogeneousQuotientTranslationsR8
open CyclicEndomorphismFixedR8 (product)
open CyclicQuotientActionExtension SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open ClassicalCompactSupportInterfaceR8 EvenDOriginalRawActorR44
open EvenDTrialityA2FieldsR44 (line line_apply)

open TrialityTorusOriginalLowerR44 TrialityTorusOriginalPreimageR44
open TrialityTorusOriginalConclusionR44

-- Keep the literal lower group and transported character opaque to elaboration.
attribute [local irreducible] TrialityTorusOriginalLowerR44.pairStabilizer
attribute [local irreducible] SelectorStabilizerGeometryR2.automorphisms
attribute [local irreducible] TrialityTorusOriginalPreimageR44.originalTheta
attribute [local irreducible] EvenDTrialityA2FieldsR44.line
attribute [local irreducible] ClassicalCompactSupportInterfaceR8.eulerTrace

/- The expensive raw construction is elaborated with an independent subgroup H.
Only the final application specializes it to the original chosen-theta subgroup. -/
namespace GenericPair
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
  [torus_comm : IsMulCommutative (actualTorus N H E)]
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

include torus_comm hsV horderD hgenD hpsi hKS hKT haS haT heta hab huH hperiod horder hgen in
private theorem raw_local_pair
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
  exact TrialityToralOriginalLocalPairR45.original_toral_local_pair
    (N:=N) («H» := H) (E:=E) (hcover:=hcover) (u:=u) (huH:=huH)
    (m:=m) (hperiod:=hperiod) (horder:=horder) (hgen:=hgen) (b:=b) (hab:=hab)
    (k:=k) (i:=i) (D:=D) (a:=a) (K:=K) (sV:=sV) (hsV:=hsV)
    (r:=r) (horderD:=horderD) (hgenD:=hgenD) (psi:=psi) (hpsi:=hpsi)
    (eS:=eS) (eT:=eT) (hKS:=hKS) (hKT:=hKT) (haS:=haS) (haT:=haT)
    (F:=F) (hFS:=hFS) (hFT:=hFT) (hpower:=hpower) (v:=v) (hv:=hv)
    (hft:=hft) (hqc:=hqc) (hdiag:=hdiag) (C:=C) (ell:=ell)
    (eta:=eta) (heta:=heta) (hp:=hp) (hInt:=hInt) (chi:=chi) (theta:=theta)
    (hline:=hline) (epsilon:=epsilon) (hepsilon:=hepsilon) (hDL:=hDL) (hBrauer:=hBrauer)

end GenericPair

variable {A : Type} [Group A] [Finite A]
  (S B : Subgroup A) [S.Normal] (T : Subgroup B) [T.Normal] (theta : Irr T)
  (hintersection : pairStabilizer T theta ⊓ (originalProjection S B).ker = T)
  (hcover : S ⊔ originalLower B T theta = ⊤) (chi : Irr S)
  (E3 Em : Subgroup (A ⧸ S)) [IsCyclic (A ⧸ S)]
local notation "H" => originalLower B T theta
local notation "th" => originalTheta S B T theta hintersection

variable (u : actualUpper S Em) (huH : (u : A) ∈ H)
  (m : ℕ) (hperiod : u^m=1) (horder : orderOf (preimageMap S Em u)=m)
  (hgen : Subgroup.zpowers (preimageMap S Em u)=⊤)
  [torus_comm : IsMulCommutative (actualTorus S H Em)]
  (b : complement S Em u →* MulAut (actualTorus S H Em))
  (hab : ∀ c t, (b c t : actualNormal S Em)=action S Em u c t)

variable (k : Type) [Field k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

variable {G V : Grp (Over (Spec (CommRingCat.of k)))}
  (i : V ⟶ G) [Mono i] [Mono i.hom.hom]
  (D : Subgroup (complement S Em u)) [D.Normal] (a : complement S Em u)
  (K : D →* Aut G) (sV : D → Aut V)
  (hsV : ∀ h, i ≫ (K h).hom=(sV h).hom ≫ i) (r : ℕ)
  (horderD : orderOf (QuotientGroup.mk' D a)=r+1)
  (hgenD : Subgroup.zpowers (QuotientGroup.mk' D a)=⊤)
  (psi : End G)
  (hpsi : ∀ h, (K h).hom ≫ psi=psi ≫ (K (conjugationAction D a h)).hom)
  (eS : actualNormal S Em →* (base k ⟶ G.X))
  (eT : actualTorus S H Em →* (base k ⟶ G.X))
  (hKS : ∀ (h : D) n, eS n ≫ (K h).hom.hom.hom=eS (action S Em u h n))
  (hKT : ∀ (h : D) t, eT t ≫ (K h).hom.hom.hom=eT (b h t))
  (haS : ∀ n, eS n ≫ psi.hom.hom=eS (action S Em u a n))
  (haT : ∀ t, eT t ≫ psi.hom.hom=eT (b a t))
  (F : End G)
  (hFS : ∀ n, eS n ≫ F.hom.hom=eS n)
  (hFT : ∀ t, eT t ≫ F.hom.hom=eT t)
  (hpower : (psi^(r+1) : End G)=F ≫ (K (powerElement D a)).hom)
  (v : actualTorus S H Em →* Aut V)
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
  (eta : actualTorus S H Em →* ℂˣ)
  (heta : ∀ c : complement S Em u, ∀ t : actualTorus S H Em, eta (b c t)=eta t)

local instance torusFintype : Fintype (actualTorus S H Em) := Fintype.ofFinite _

local instance rawFinite : Finite ((actualNormal S Em) ⋊[action S Em u] (complement S Em u)) :=
  Finite.of_equiv ((actualNormal S Em) × complement S Em u) SemidirectProduct.equivProd.symm


include torus_comm hsV horderD hgenD hpsi hKS hKT haS haT heta hab huH hperiod horder hgen in
/-- The actual raw complementary construction joins with the SAME odd-primary
operator construction on the original preimages and lower normalizer. -/
theorem original_toral_conclusion_from_raw
    [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hInt : IntegerTraceInput C)
    (hline : ∀ t : actualTorus S H Em, line eta t = th (torusOriginal S H Em t))
    (epsilon : ℤ) (hepsilon : epsilon * epsilon = 1)
    (hDL : ∀ n : actualNormal S Em,
      (Nat.card (actualTorus S H Em) : ℂ)⁻¹ * ∑ t : actualTorus S H Em,
        line eta t * eulerTrace C X ell normal (n,t) =
      (epsilon : ℂ) * normalCharacter S chi (actualUpper S Em) (le_quotientPreimage S Em) n)
    (hBrauer : ∀ (J : Type) [Group J] [Finite J], BrauerRealisationInput J)
    (hinv : ∀ a : A, ∀ n : S, chi (conjugationAction S a n) = chi n)
    (j : B) (hinverter : ∀ t : T, conjugationAction T j t = t⁻¹)
    (hpi : originalProjection S B j = 1)
    [IsCyclic (primaryLower T theta (originalProjection S B) E3 ⧸
      T.subgroupOf (primaryLower T theta (originalProjection S B) E3))]
    (hodd : Odd (Nat.card (primaryLower T theta (originalProjection S B) E3 ⧸
      T.subgroupOf (primaryLower T theta (originalProjection S B) E3))))
    (hoddE3 : Odd (Nat.card E3))
    (R : (T → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (degreeSign : ℕ)
    (hchi : ∀ x, chi x = ((-1 : cyclotomicClosure)^degreeSign * R theta.closureValue x : ℂ))
    (hGalois : ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (x : S),
      R (fun t => tau (theta.closureValue t)) x = tau (R theta.closureValue x))
    (hinner : ∀ x : S,
      R (fun t => theta.closureValue (conjugationAction T j t)) x =
        R theta.closureValue
          (originalInverter S B j hpi * x * (originalInverter S B j hpi)⁻¹))
    (hcomp : Em.IsComplement' E3) :
    ∃ Xm : OnPreimage S chi Em,
    ∃ Ym : OnPreimage (S.subgroupOf H) th
        (Em.comap (commonQuotientEquiv S H hcover).toMonoidHom),
    ∃ X3 : OnPreimage S chi E3,
      X3.val.field = chi.field ∧
    ∃ Y3 : OnPreimage (S.subgroupOf H) th
        (E3.comap (commonQuotientEquiv S H hcover).toMonoidHom),
      Y3.val.field = theta.field ∧
    ∃ (Xfull : CharacterExtensions S chi) (Yfull : CharacterExtensions (S.subgroupOf H) th),
      restrictionToPreimage S chi Em Xfull = Xm ∧
      restrictionToPreimage S chi E3 Xfull = X3 ∧
      restrictionToPreimage (S.subgroupOf H) th
        (Em.comap (commonQuotientEquiv S H hcover).toMonoidHom) Yfull = Ym ∧
      restrictionToPreimage (S.subgroupOf H) th
        (E3.comap (commonQuotientEquiv S H hcover).toMonoidHom) Yfull = Y3 ∧
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
        FixesFieldInCyclotomicClosure theta.field tau → ∃ line : A ⧸ S →* ℂˣ,
          (∀ a : A, (tau (Xfull.val.closureValue a) : ℂ) =
            (line (QuotientGroup.mk' S a) : ℂ) * Xfull a) ∧
          (∀ h : H, (tau (Yfull.val.closureValue h) : ℂ) =
            (line (QuotientGroup.mk' S (h : A)) : ℂ) * Yfull h) := by
  obtain ⟨Xm,Ym,hm⟩ := GenericPair.raw_local_pair
    (N:=S) («H»:=H) (E:=Em) (torus_comm:=torus_comm) (theta:=th) (hcover:=hcover) (u:=u) (huH:=huH)
    (m:=m) (hperiod:=hperiod) (horder:=horder) (hgen:=hgen) (b:=b) (hab:=hab)
    (k:=k) (i:=i) (D:=D) (a:=a) (K:=K) (sV:=sV) (hsV:=hsV)
    (r:=r) (horderD:=horderD) (hgenD:=hgenD) (psi:=psi) (hpsi:=hpsi)
    (eS:=eS) (eT:=eT) (hKS:=hKS) (hKT:=hKT) (haS:=haS) (haT:=haT)
    (F:=F) (hFS:=hFS) (hFT:=hFT) (hpower:=hpower) (v:=v) (hv:=hv)
    (hft:=hft) (hqc:=hqc) (hdiag:=hdiag) (C:=C) (ell:=ell)
    (eta:=eta) (heta:=heta) (hp:=hp) (hInt:=hInt) (chi:=chi)
    (hline:=hline) (epsilon:=epsilon) (hepsilon:=hepsilon) (hDL:=hDL) (hBrauer:=hBrauer)
  refine ⟨Xm,Ym,?_⟩
  exact TrialityTorusOriginalConclusionR44.original_toral_conclusion
    S B T theta hintersection hcover chi E3 (hBrauer A) (hBrauer H) hinv j hinverter hpi
    hodd (hBrauer _) hoddE3 (hBrauer _) R degreeSign hchi hGalois hinner Em hcomp Xm Ym hm

end Feit.TrialityToralRawOriginalConclusionR45
