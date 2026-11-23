import Feit.TrialityCoprimeOriginalComplementR45
import Feit.CyclicJoiningSource
import Feit.CentralInflationTransportR34

/-! Transport the SAME ordinary toral T2 pair through the actual corrected
root complement. Both subgroup carriers and the common quotient line are
constructed from the original Am and Um. The input pair is the output of
the raw toral projector/tensor/determinant constructor; no fresh extension
or matched representation is selected in this transport. The final raw
source caller must supply that constructor, not assume this local result. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.TrialityCoprimeOriginalTransportR45
open CharacterExtensions TrialityCoprimeOriginalComplementR45
open VirtualFiberProduct

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal] (E : Subgroup (A ⧸ N))

/-- The source torus inside the actual normal copy retains its original
intersection coordinates in H. -/
def torusOriginal : actualTorus N H E ≃* N.subgroupOf H where
  toFun t := ⟨⟨t.val.val.val,t.property⟩,t.val.property⟩
  invFun t := ⟨⟨⟨t.val.val,(le_quotientPreimage N E) t.property⟩,t.property⟩,t.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem torusOriginal_val (t : actualTorus N H E) :
    ((torusOriginal N H E t : H) : A) = ((t.val : actualUpper N E) : A) := rfl

variable (hcover : N ⊔ H = ⊤)

abbrev canonicalLower := quotientPreimage (N.subgroupOf H)
  (E.comap (commonQuotientEquiv N H hcover).toMonoidHom)

/-- The original lower preimage with the two literal subgroup coordinates
in the order required by cyclic joining. -/
def canonicalLowerEquiv : actualLower N H E ≃* canonicalLower N H E hcover where
  toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  invFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem canonicalLowerEquiv_val (x : actualLower N H E) :
    ((canonicalLowerEquiv N H E hcover x : H) : A) = (x.val : A) := rfl

variable (u : actualUpper N E) (huH : (u : A)∈H)
  (m : ℕ) (hperiod : u^m=1) (horder : orderOf (preimageMap N E u)=m)
  (hgen : Subgroup.zpowers (preimageMap N E u)=⊤)

def complementQuotientEquiv : complement N E u ≃* E :=
  MulEquiv.ofBijective ((preimageMap N E).domRestrict (complement N E u))
    (projected_complement_bijective N E u m hperiod horder hgen)

theorem projection_ambient
    (x : (actualNormal N E) ⋊[action N E u] (complement N E u)) :
    preimageMap N E (ambientEquiv N E u m hperiod horder hgen x) =
      complementQuotientEquiv N E u m hperiod horder hgen x.right := by
  have hn : preimageMap N E (x.left : actualUpper N E)=1 := by
    have hh : (x.left : actualUpper N E) ∈ (preimageMap N E).ker := by
      rw [preimageMap_kernel]
      exact x.left.property
    exact hh
  change preimageMap N E ((x.left : actualUpper N E)*(x.right : actualUpper N E)) =
    preimageMap N E (x.right : actualUpper N E)
  rw [map_mul,hn,one_mul]

theorem projection_inverse (x : actualUpper N E) :
    (complementQuotientEquiv N E u m hperiod horder hgen).symm (preimageMap N E x) =
      ((ambientEquiv N E u m hperiod horder hgen).symm x).right := by
  apply (complementQuotientEquiv N E u m hperiod horder hgen).injective
  rw [MulEquiv.apply_symm_apply]
  have hh := projection_ambient N E u m hperiod horder hgen
    ((ambientEquiv N E u m hperiod horder hgen).symm x)
  simpa only [MulEquiv.apply_symm_apply] using hh

variable (b : complement N E u →* MulAut (actualTorus N H E))
  (hab : ∀ c t, (b c t : actualNormal N E) = action N E u c t)

local notation "Raw" => (actualNormal N E) ⋊[action N E u] (complement N E u)
local notation "RawLower" => EvenDOriginalAmbientFibreR44.lower
  (action N E u) (actualTorus N H E) b hab
local notation "eA" => ambientEquiv N E u m hperiod horder hgen

def lowerActualEquiv : RawLower ≃* canonicalLower N H E hcover :=
  (lowerEquiv N H E u b hab huH m hperiod horder hgen).trans
    (canonicalLowerEquiv N H E hcover)

@[simp] theorem lowerActualEquiv_val (x : RawLower) :
    ((lowerActualEquiv N H E hcover u huH m hperiod horder hgen b hab x : H) : A) =
      (eA x.val : A) := rfl

local instance rawFinite : Finite Raw :=
  Finite.of_equiv ((actualNormal N E) × complement N E u) SemidirectProduct.equivProd.symm

include huH hperiod horder hgen hab in
/-- Preserve the same ordinary X/Y and quotient return on literal Am/Um.
The source restrictions are those of the already constructed raw pair. -/
theorem same_pair_on_original_preimages
    (chi : Irr N) (theta : Irr (N.subgroupOf H))
    (X0 : Irr Raw) (Y0 : Irr RawLower)
    (hX : ∀ n : actualNormal N E, X0 (SemidirectProduct.inl n) =
      normalCharacter N chi (actualUpper N E) (le_quotientPreimage N E) n)
    (hY : ∀ t : actualTorus N H E,
      Y0 ⟨SemidirectProduct.inl t.val,t.property⟩ = theta (torusOriginal N H E t))
    (hreturn : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure theta.field tau →
      ∃ ell : complement N E u →* ℂˣ,
        (∀ x : Raw, (tau (X0.closureValue x) : ℂ) = (ell x.right : ℂ)*X0 x) ∧
        (∀ y : RawLower, (tau (Y0.closureValue y) : ℂ) = (ell y.val.right : ℂ)*Y0 y)) :
    ∃ Xm : OnPreimage N chi E,
    ∃ Ym : OnPreimage (N.subgroupOf H) theta
        (E.comap (commonQuotientEquiv N H hcover).toMonoidHom),
      Xm.val.field=X0.field ∧ Ym.val.field=Y0.field ∧
      (∀ x : Raw, Xm (eA x)=X0 x) ∧
      (∀ y : RawLower, Ym (lowerActualEquiv N H E hcover u huH m hperiod horder hgen b hab y)=Y0 y) ∧
      CyclicJoining.LocalCommonReturn N (N.subgroupOf H) chi theta
        (commonQuotientEquiv N H hcover) E Xm Ym := by
  let eL := lowerActualEquiv N H E hcover u huH m hperiod horder hgen b hab
  let XX := pullbackIrr (eA).symm X0
  let YY := pullbackIrr eL.symm Y0
  have hXX (n : actualNormal N E) : XX n.val =
      normalCharacter N chi (actualUpper N E) (le_quotientPreimage N E) n := by
    have he : (eA).symm n.val = SemidirectProduct.inl n := by
      apply (eA).injective
      rw [MulEquiv.apply_symm_apply,ambientEquiv_apply]
      exact (mul_one n.val).symm
    simpa only [XX,pullbackIrr_apply,he] using hX n
  have hYY (n : (N.subgroupOf H).subgroupOf (canonicalLower N H E hcover)) :
      YY n.val = normalCharacter (N.subgroupOf H) theta (canonicalLower N H E hcover)
        (le_quotientPreimage (N.subgroupOf H)
          (E.comap (commonQuotientEquiv N H hcover).toMonoidHom)) n := by
    let n0 : N.subgroupOf H := Subgroup.subgroupOfEquivOfLe
      (le_quotientPreimage (N.subgroupOf H)
        (E.comap (commonQuotientEquiv N H hcover).toMonoidHom)) n
    let t := (torusOriginal N H E).symm n0
    let y : RawLower := ⟨SemidirectProduct.inl t.val,t.property⟩
    have he : eL y=n.val := by
      apply Subtype.ext
      apply Subtype.ext
      rw [lowerActualEquiv_val]
      change ((t.val.val : actualUpper N E) : A)*1=(((n : canonicalLower N H E hcover) : H) : A)
      rw [mul_one]
      exact congrArg (fun z : N.subgroupOf H => ((z : H) : A))
        ((torusOriginal N H E).apply_symm_apply n0)
    simp only [YY,pullbackIrr_apply]
    rw [← he,MulEquiv.symm_apply_apply]
    rw [normalCharacter_apply]
    change Y0 y=theta n0
    exact (hY t).trans (congrArg theta ((torusOriginal N H E).apply_symm_apply n0))
  let Xm : OnPreimage N chi E := ⟨XX,hXX⟩
  let Ym : OnPreimage (N.subgroupOf H) theta
      (E.comap (commonQuotientEquiv N H hcover).toMonoidHom) := ⟨YY,hYY⟩
  refine ⟨Xm,Ym,VirtualCentralizer.pullbackIrr_field _ _,
    VirtualCentralizer.pullbackIrr_field _ _,?_,?_,?_⟩
  · intro x
    exact by simp only [Xm,XX,pullbackIrr_apply,MulEquiv.symm_apply_apply]
  · intro y
    exact by simp only [Ym,YY,eL,pullbackIrr_apply,MulEquiv.symm_apply_apply]
  · intro tau hfix
    obtain ⟨ell,hupper,hlower⟩ := hreturn tau hfix
    let line := ell.comp (complementQuotientEquiv N E u m hperiod horder hgen).symm.toMonoidHom
    refine ⟨line,?_,?_⟩
    · intro x
      have hh := hupper ((eA).symm x)
      simpa only [Xm,XX,CentralInflationTransportR34.pullback_closureValue,
        pullbackIrr_apply,line,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
        projection_inverse] using hh
    · intro y
      have hcoord : preimageMap N E (eA (eL.symm y).val) =
          ComplementTransport.factorEquiv (commonQuotientEquiv N H hcover) E
            (preimageMap (N.subgroupOf H)
              (E.comap (commonQuotientEquiv N H hcover).toMonoidHom) y) := by
        apply Subtype.ext
        change QuotientGroup.mk' N (eA (eL.symm y).val : A) = QuotientGroup.mk' N ((y : H) : A)
        apply congrArg (QuotientGroup.mk' N)
        have hv := lowerActualEquiv_val N H E hcover u huH m hperiod horder hgen b hab (eL.symm y)
        simpa only [eL,MulEquiv.apply_symm_apply] using hv.symm
      have hp := projection_ambient N E u m hperiod horder hgen (eL.symm y).val
      have hq : (complementQuotientEquiv N E u m hperiod horder hgen).symm
          (ComplementTransport.factorEquiv (commonQuotientEquiv N H hcover) E
            (preimageMap (N.subgroupOf H)
              (E.comap (commonQuotientEquiv N H hcover).toMonoidHom) y)) =
          (eL.symm y).val.right := by
        rw [← hcoord,hp,MulEquiv.symm_apply_apply]
      have hh := hlower (eL.symm y)
      simpa only [Ym,YY,CentralInflationTransportR34.pullback_closureValue,
        pullbackIrr_apply,line,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,hq] using hh

end Feit.TrialityCoprimeOriginalTransportR45
