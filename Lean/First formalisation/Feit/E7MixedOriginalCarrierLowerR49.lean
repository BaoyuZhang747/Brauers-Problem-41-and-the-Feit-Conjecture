import Feit.E7MixedOriginalLowerPackageR49
import Feit.E7MixedOriginalCyclicQuotientR49
import Feit.E7MixedOriginalCommonModelR49

/-! Substitute the SAME original generated carrier into the checked lower
construction. The finite Lang transport supplies B, h and its coordinates;
this file constructs their subgroup-of-H coordinates, cyclic quotient,
power element and normal containment. The phase j has already been selected.
No second quotient model or lower line is chosen as an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7MixedOriginalCarrierLowerR49
open CyclicNormCarrier CentralCocycleExtension E7MixedQuotientCocycleR48
open E7MixedUpperLinearizationR49 E7MixedOriginalClosureRootsR49

theorem exists_original_carrier_lower
    {A C U T : Type*} [Group A] [Finite A] [Group C] [Group U] [Group T]
    (S D B : Subgroup A) [S.Normal] [D.Normal]
    (h : A) (hSD : S≤D) (hBD : B≤D)
    (hn : h∈Subgroup.normalizer (B : Set A))
    (f : ℕ) (hf : 2∣f) (hperiod : period D h=f)
    (model : (A⧸S) ≃* C2 × Cf f)
    (hcover : S⊔carrier B h=⊤)
    (hBfield : ∀ b : B, (model (QuotientGroup.mk' S b.val)).2=1)
    (hhfield : (model (QuotientGroup.mk' S h)).2=Multiplicative.ofAdd (1 : ZMod f))
    (hhdiagonal : (model (QuotientGroup.mk' S h)).1=1)
    (L : Subgroup B) (c u delta : B) (hcL : c∈L) (huL : u∈L)
    (hLfix : ∀ l : L, h*(l.val.val)*h⁻¹=l.val.val)
    (hLdiagonal : ∀ l : L, (model (QuotientGroup.mk' S l.val.val)).1=1)
    (hdeltaDiagonal : (model (QuotientGroup.mk' S delta.val)).1=signGenerator)
    (p nB a m j : ℕ) [NeZero p] [NeZero nB] [NeZero (2*(p-1))]
    (hp : 1<p) (hfvalue : f=2^a*m) (hcoprime : nB.Coprime p)
    (hdelta : h*delta.val*h⁻¹=delta.val^p)
    (e : B ≃* C × (U × T)) (c0 : C) (u0 : U) (d0 : T)
    (hc : e c=(c0,1,1)) (hu : e u=(1,u0,1)) (hd : e delta=(1,1,d0))
    (hcgen : ∀ x : C, x∈Subgroup.zpowers c0)
    (hugen : ∀ x : U, x∈Subgroup.zpowers u0)
    (hdgen : ∀ x : T, x∈Subgroup.zpowers d0)
    (hcorder : orderOf c0=nB) (huorder : orderOf u0=p)
    (hetad : 2*(p-1)∣orderOf d0) (hetaB : 2*(p-1)∣nB)
    (iota : C2→*cyclotomicClosureˣ) (hiota : iota signGenerator=-1)
    (hpower : h^f=c.val^(m*j)) (hcS : c.val∈S) (huS : u.val∈S)
    (hbasewords : ∀ b : B, ∃ r t v : ℕ, b=c^r*u^t*delta^v) :
    let H := carrier B h
    let N := S.subgroupOf H
    let base := B.subgroupOf H
    let lift := (Subgroup.subgroupOfEquivOfLe (le_carrier B h)).symm
    let lowerModel := E7MixedOriginalCommonModelR49.lowerModel S H hcover f model
    ∃ (Q : H→cyclotomicClosureˣ)
      (Y : Extension N (finiteCocycle N f hf lowerModel)→*cyclotomicClosureˣ)
      (line : N→*ℂˣ),
      Q 1=1 ∧
      (∀ x y, Q x*Q y=iota (finiteCocycle N f hf lowerModel
        (QuotientGroup.mk' N x) (QuotientGroup.mk' N y))*Q (x*y)) ∧
      (∀ r t v k : ℕ, Q (((lift c).val^r*(lift u).val^t*(lift delta).val^v)*
          (generator B h)^k)=
        root nB^r*root p^t*root (2*(p-1))^v*(root (nB*2^a)^j)^k) ∧
      (∀ x, Y x=iota x.scalar*Q x.base) ∧
      (∀ n : N, (line n : ℂ)=((Q n.val : cyclotomicClosure) : ℂ)) ∧
      characterField (fun n => (line n : ℂ))=cyclotomicField (nB*p) := by
  let H := carrier B h
  let N := S.subgroupOf H
  let base := B.subgroupOf H
  let eb : base ≃* B := Subgroup.subgroupOfEquivOfLe (le_carrier B h)
  let lift := eb.symm
  let lowerModel := E7MixedOriginalCommonModelR49.lowerModel S H hcover f model
  let LH : Subgroup base := L.map lift.toMonoidHom
  letI : base.Normal := E7MixedOriginalCarrierGeometryR49.original_base_normal B h hn
  have hpow : h^period D h∈B := by
    rw [hperiod,hpower]
    exact B.pow_mem c.property _
  have hinter := E7MixedOriginalCarrierGeometryR49.original_intersection D B h hBD hn hpow
  have hNB : N≤base := by
    intro x hx
    change x.val∈B
    rw [←hinter]
    exact ⟨x.property,hSD hx⟩
  have hBL : L⊔Subgroup.zpowers delta=⊤ := by
    apply top_unique
    intro x _
    obtain ⟨r,t,v,rfl⟩ := hbasewords x
    have hcL' : c∈L⊔Subgroup.zpowers delta := (show L≤L⊔Subgroup.zpowers delta from le_sup_left) hcL
    have huL' : u∈L⊔Subgroup.zpowers delta := (show L≤L⊔Subgroup.zpowers delta from le_sup_left) huL
    have hdL' : delta∈L⊔Subgroup.zpowers delta := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    exact (L⊔Subgroup.zpowers delta).mul_mem
      ((L⊔Subgroup.zpowers delta).mul_mem
        ((L⊔Subgroup.zpowers delta).pow_mem hcL' r)
        ((L⊔Subgroup.zpowers delta).pow_mem huL' t))
      ((L⊔Subgroup.zpowers delta).pow_mem hdL' v)
  have hBLH : LH⊔Subgroup.zpowers (lift delta)=⊤ := by
    change L.map lift.toMonoidHom⊔Subgroup.zpowers (lift.toMonoidHom delta)=⊤
    rw [←MonoidHom.map_zpowers lift.toMonoidHom delta,←Subgroup.map_sup,hBL]
    exact Subgroup.map_top_of_surjective _ lift.surjective
  have hLHfix (l : LH) : conjugationAction base (generator B h) l.val=l.val := by
    obtain ⟨l0,hl0,he⟩ := l.property
    apply Subtype.ext
    apply Subtype.ext
    change h*l.val.val.val*h⁻¹=l.val.val.val
    have hv : l.val.val.val=l0.val := congrArg (fun x : base => x.val.val) he.symm
    rw [hv]
    exact hLfix ⟨l0,hl0⟩
  have hLHdiagonal (l : LH) :
      (lowerModel (QuotientGroup.mk' N l.val.val)).1=1 := by
    obtain ⟨l0,hl0,he⟩ := l.property
    change (model (QuotientGroup.mk' S l.val.val.val)).1=1
    have hv : l.val.val.val=l0.val := congrArg (fun x : base => x.val.val) he.symm
    rw [hv]
    exact hLdiagonal ⟨l0,hl0⟩
  have hdeltaH : conjugationAction base (generator B h) (lift delta)=(lift delta)^p := by
    apply Subtype.ext
    apply Subtype.ext
    exact hdelta
  have hwordsH : ∀ x : H, ∃ r t v k : ℕ,
      x=((lift c).val^r*(lift u).val^t*(lift delta).val^v)*(generator B h)^k := by
    intro x
    obtain ⟨r,t,v,k,hx⟩ :=
      E7MixedOriginalCarrierGeometryR49.original_monomial_words B c u delta h hn hbasewords x
    exact ⟨r,t,v,k,Subtype.ext hx⟩
  have hgen := E7MixedOriginalCyclicQuotientR49.quotient_generated
    base (lift c) (lift u) (lift delta) (generator B h) hwordsH
  have horder : orderOf (QuotientGroup.mk' base (generator B h))=f :=
    (E7MixedOriginalCyclicQuotientR49.original_quotient_order D B h hBD hinter).trans hperiod
  have hpowerH : CyclicQuotientActionExtension.powerElement base (generator B h)=
      (lift c)^(m*j) :=
    E7MixedOriginalCyclicQuotientR49.original_power_element D B h hBD hinter c m j
      (by simpa only [hperiod] using hpower)
  have hbasewordsH (x : base) : ∃ r t v : ℕ,
      x.val=((lift c).val^r*(lift u).val^t)*(lift delta).val^v := by
    obtain ⟨r,t,v,hx⟩ := hbasewords (eb x)
    refine ⟨r,t,v,?_⟩
    apply Subtype.ext
    exact congrArg (fun z : B => z.val) hx
  exact E7MixedOriginalLowerPackageR49.exists_same_lower_package
    N f hf lowerModel base hNB (generator B h)
    (fun x => hBfield (eb x)) hhfield hhdiagonal
    LH (lift c) (lift u) (lift delta) hBLH hLHfix hLHdiagonal hdeltaDiagonal
    p nB a m j hp hfvalue hcoprime hdeltaH (eb.trans e) c0 u0 d0
    (by simpa only [MulEquiv.trans_apply,lift,MulEquiv.apply_symm_apply] using hc)
    (by simpa only [MulEquiv.trans_apply,lift,MulEquiv.apply_symm_apply] using hu)
    (by simpa only [MulEquiv.trans_apply,lift,MulEquiv.apply_symm_apply] using hd)
    hcgen hugen hdgen hcorder huorder hetad hetaB iota hiota
    hgen horder hpowerH hcS huS hbasewordsH

set_option pp.maxSteps 20000 in
#check exists_original_carrier_lower
end Feit.E7MixedOriginalCarrierLowerR49
