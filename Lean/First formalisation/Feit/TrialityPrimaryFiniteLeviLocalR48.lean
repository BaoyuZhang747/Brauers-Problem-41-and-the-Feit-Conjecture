import Feit.TrialityFiniteLeviOriginalLocalR48

/-! The non-toral triality Step3 finite-Levi construction lives on the
actual primary preimages. The lower primary preimage may be nonsplit:
there is no cyclic root, complement or independent lower action here.
The finite algebraic action, integer compact-support trace and normal-only
DL comparison are precise cited inputs. We construct the same original
local pair and the quotient line needed by primary cyclic joining. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityPrimaryFiniteLeviLocalR48
open CharacterExtensions VirtualFiberProduct ClassicalCompactSupportInterfaceR8
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalTransportR45

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal] (E : Subgroup (A ⧸ N))
  (hcover : N ⊔ H=⊤)

local notation "AE" => actualUpper N E
local notation "NE" => actualNormal N E
local notation "HE" => actualLower N H E
local notation "ME" => Subgroup.subgroupOf (actualNormal N E) (actualLower N H E)

include hcover in
/-- The full original primary preimages still form the same supplement. -/
theorem primary_cover : NE ⊔ HE=⊤ := by
  apply top_unique
  intro x _
  have hx : (x : A)∈N ⊔ H := by rw [hcover]; trivial
  obtain ⟨n,hn,h,hh,he⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  have hnE : n∈AE := le_quotientPreimage N E hn
  have hhE : h∈AE := by
    have : h=n⁻¹*(x : A) := by rw [← he]; group
    rw [this]
    exact (AE).mul_mem ((AE).inv_mem hnE) x.property
  have hxE : (⟨n,hnE⟩ : AE) * ⟨h,hhE⟩=x := Subtype.ext he
  rw [← hxE]
  exact Subgroup.mul_mem_sup hn hh

/-- The lower normal character is the SAME original character on N∩H. -/
def lowerNormalOriginal : ME ≃* N.subgroupOf H where
  toFun t := ⟨⟨t.val.val.val,t.val.property⟩,t.property⟩
  invFun t := ⟨⟨⟨t.val.val,le_quotientPreimage N E t.property⟩,t.val.property⟩,t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable (chi : Irr N) (theta : Irr (N.subgroupOf H))
local notation "chiE" => normalCharacter N chi AE (le_quotientPreimage N E)
local notation "thetaE" => pullbackIrr (lowerNormalOriginal N H E) theta

variable {k : Type} [Field k] {p : ℕ}
/-- Exact cited compact-support inputs on the genuine primary fibre. -/
structure Source where
  cohomology : PublishedCompactSupport k p
  variety : Geometry k
  prime : CoefficientPrime p
  action : VirtualDiagonalCentralizer.Ambient NE HE →* CategoryTheory.Aut variety.obj
  sign : ℕ
  char_prime : p.Prime
  integerTrace : IntegerTraceInput cohomology
  upperInvariant : ∀ a n, chiE (conjugationAction NE a n)=chiE n
  lowerInvariant : ∀ h t, thetaE (conjugationAction ME h t)=thetaE t
  fields : chi.field ≤ theta.field
  normalDL : FiniteBimoduleContractionR8.contract
    (fun x => eulerTrace cohomology variety prime action
      (VirtualDiagonalCentralizer.normalProductInclusion NE HE x))
    (thetaE : _ → ℂ) = fun n => (-1 : ℂ)^sign * chiE n
  brauer : ∀ (J : Type) [Group J] [Finite J], BrauerRealisationInput J

#check Source

theorem original_primary_pair_from_compact_support
    [IsCyclic (A ⧸ N)] [IsAlgClosed k] [CharP k p]
    (D : Source N H E chi theta (k := k) (p := p)) :
    TrialityFiniteLeviOriginalLocalR48.LocalConclusion N H E hcover chi theta := by
  letI : IsCyclic (AE ⧸ NE) := (preimageQuotientEquiv N E).isCyclic.mpr inferInstance
  have hf : (chiE).field ≤ (thetaE).field := by
    simpa only [normalCharacter_field,VirtualCentralizer.pullbackIrr_field] using D.fields
  obtain ⟨X0,Y0,hr⟩ := TrialityFiniteLeviOriginalPairR47.original_pair_from_compact_support
    D.cohomology D.variety D.prime NE HE D.action D.sign D.char_prime D.integerTrace
    (primary_cover N H E hcover) chiE thetaE D.upperInvariant D.lowerInvariant hf D.normalDL D.brauer
  let eL := canonicalLowerEquiv N H E hcover
  let YY := pullbackIrr eL.symm Y0.val
  have hy (n : (N.subgroupOf H).subgroupOf (canonicalLower N H E hcover)) :
      YY n.val = normalCharacter (N.subgroupOf H) theta (canonicalLower N H E hcover)
        (le_quotientPreimage (N.subgroupOf H)
          (E.comap (commonQuotientEquiv N H hcover).toMonoidHom)) n := by
    let n0 : N.subgroupOf H := Subgroup.subgroupOfEquivOfLe
      (le_quotientPreimage (N.subgroupOf H)
        (E.comap (commonQuotientEquiv N H hcover).toMonoidHom)) n
    let t := (lowerNormalOriginal N H E).symm n0
    have he : eL t.val=n.val := rfl
    simp only [YY,pullbackIrr_apply]
    rw [← he,MulEquiv.symm_apply_apply,Y0.property]
    rw [normalCharacter_apply]
    simp only [pullbackIrr_apply]
    exact congrArg theta ((lowerNormalOriginal N H E).apply_symm_apply n0)
  let X : OnPreimage N chi E := X0
  let Y : OnPreimage (N.subgroupOf H) theta
      (E.comap (commonQuotientEquiv N H hcover).toMonoidHom) := ⟨YY,hy⟩
  unfold TrialityFiniteLeviOriginalLocalR48.LocalConclusion
  refine ⟨X,Y,?_⟩
  intro tau hfix
  have ht : (thetaE).field=theta.field := VirtualCentralizer.pullbackIrr_field _ _
  obtain ⟨lam,hu,hl⟩ := hr tau (by rwa [ht])
  let line := lam.comp (preimageQuotientEquiv N E).symm.toMonoidHom
  have hcoord (x : AE) : line (preimageMap N E x)=lam (QuotientGroup.mk' NE x) := by
    dsimp only [line,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom]
    apply congrArg lam
    apply (preimageQuotientEquiv N E).injective
    rw [MulEquiv.apply_symm_apply,preimageQuotientEquiv_mk]
  refine ⟨line,?_,?_⟩
  · intro x
    rw [hcoord]
    exact hu x
  · intro y
    have hfactor : preimageMap N E (eL.symm y).val =
        ComplementTransport.factorEquiv (commonQuotientEquiv N H hcover) E
          (preimageMap (N.subgroupOf H)
            (E.comap (commonQuotientEquiv N H hcover).toMonoidHom) y) := by
      apply Subtype.ext
      rfl
    have hline : line (ComplementTransport.factorEquiv (commonQuotientEquiv N H hcover) E
        (preimageMap (N.subgroupOf H)
          (E.comap (commonQuotientEquiv N H hcover).toMonoidHom) y)) =
        lam (QuotientGroup.mk' NE (eL.symm y).val) := by
      rw [← hfactor,hcoord]
    have hh := hl (eL.symm y)
    simpa only [Y,YY,CentralInflationTransportR34.pullback_closureValue,
      pullbackIrr_apply,hline] using hh

#check original_primary_pair_from_compact_support
end Feit.TrialityPrimaryFiniteLeviLocalR48
