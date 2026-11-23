import Feit.E7MixedOriginalLowerConstructionR49
import Feit.E7MixedOriginalNormalCoefficientFieldR49
import Feit.E7MixedOriginalNormalGeneratorsR49
import Feit.E7MixedUpperLinearizationR49

/-! One lower construction supplies both the projective factor law and
the exact normal character field. The phase j is fixed before this theorem;
all carrier data refer to that same j. The line/field and delta-squared
normal generators are derived, not independent source outcomes. -/
noncomputable section
namespace Feit.E7MixedOriginalLowerPackageR49
open CentralCocycleExtension E7MixedQuotientCocycleR48
open E7MixedUpperLinearizationR49 E7MixedOriginalClosureRootsR49

theorem exists_same_lower_package
    {A C U T : Type*} [Group A] [Group C] [Group U] [Group T]
    (N : Subgroup A) [N.Normal]
    (f : ℕ) (hf : 2∣f) (model : (A⧸N) ≃* C2 × Cf f)
    (B : Subgroup A) [B.Normal] (hNB : N≤B) (h : A)
    (hB : ∀ b : B, (model (QuotientGroup.mk' N b.val)).2=1)
    (hhfield : (model (QuotientGroup.mk' N h)).2=Multiplicative.ofAdd (1 : ZMod f))
    (hhdiagonal : (model (QuotientGroup.mk' N h)).1=1)
    (L : Subgroup B) (c u delta : B) (hBL : L⊔Subgroup.zpowers delta=⊤)
    (hLfix : ∀ l : L, conjugationAction B h l.val=l.val)
    (hLdiagonal : ∀ l : L, (model (QuotientGroup.mk' N l.val.val)).1=1)
    (hdeltaDiagonal : (model (QuotientGroup.mk' N delta.val)).1=signGenerator)
    (p nB a m j : ℕ) [NeZero p] [NeZero nB] [NeZero (2*(p-1))]
    (hp : 1<p) (hfvalue : f=2^a*m) (hcoprime : nB.Coprime p)
    (hdelta : conjugationAction B h delta=delta^p)
    (e : B ≃* C × (U × T)) (c0 : C) (u0 : U) (d0 : T)
    (hc : e c=(c0,1,1)) (hu : e u=(1,u0,1)) (hd : e delta=(1,1,d0))
    (hcgen : ∀ x : C, x∈Subgroup.zpowers c0)
    (hugen : ∀ x : U, x∈Subgroup.zpowers u0)
    (hdgen : ∀ x : T, x∈Subgroup.zpowers d0)
    (hcorder : orderOf c0=nB) (huorder : orderOf u0=p)
    (hetad : 2*(p-1)∣orderOf d0) (hetaB : 2*(p-1)∣nB)
    (iota : C2→*cyclotomicClosureˣ) (hiota : iota signGenerator=-1)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' B h)=⊤)
    (horder : orderOf (QuotientGroup.mk' B h)=f)
    (hpower : CyclicQuotientActionExtension.powerElement B h=c^(m*j))
    (hcN : c.val∈N) (huN : u.val∈N)
    (hbasewords : ∀ b : B, ∃ r t v : ℕ, b.val=(c.val^r*u.val^t)*delta.val^v) :
    ∃ (Q : A→cyclotomicClosureˣ)
      (Y : Extension N (finiteCocycle N f hf model)→*cyclotomicClosureˣ)
      (line : N→*ℂˣ),
      Q 1=1 ∧
      (∀ x y, Q x*Q y=iota (finiteCocycle N f hf model
        (QuotientGroup.mk' N x) (QuotientGroup.mk' N y))*Q (x*y)) ∧
      (∀ r t v k : ℕ, Q ((c.val^r*u.val^t*delta.val^v)*h^k)=
        root nB^r*root p^t*root (2*(p-1))^v*(root (nB*2^a)^j)^k) ∧
      (∀ x, Y x=iota x.scalar*Q x.base) ∧
      (∀ n : N, (line n : ℂ)=((Q n.val : cyclotomicClosure) : ℂ)) ∧
      characterField (fun n => (line n : ℂ))=cyclotomicField (nB*p) := by
  have hzc : root nB^orderOf c0=1 := by rw [hcorder]; exact (root_primitive nB).pow_eq_one
  have hxu : root p^orderOf u0=1 := by rw [huorder]; exact (root_primitive p).pow_eq_one
  have hed : root (2*(p-1))^orderOf d0=1 := root_period _ _ hetad
  have heta : root (2*(p-1))^(p-1)=iota signGenerator := by
    rw [hiota]
    exact eta_negative p hp
  have homega : (root (nB*2^a)^j)^f=root nB^(m*j) := by
    rw [hfvalue]
    exact phase_power nB (2^a) m j
  obtain ⟨Q,Y,hQ1,hQmul,hQc,hQu,hQd,hQh,hmono,hY⟩ :=
    E7MixedOriginalLowerConstructionR49.exists_original_lower_construction
      N f hf model signGenerator signGenerator_square B h hB hhfield hhdiagonal
      L c u delta hBL hLfix hLdiagonal hdeltaDiagonal p (by omega) hdelta
      e c0 u0 d0 hc hu hd hcgen hugen hdgen iota
      (root nB) (root p) (root (2*(p-1))) (root (nB*2^a)^j)
      hzc hxu hed heta hgen horder m j hpower homega
  have hd2N : delta.val^2∈N := by
    apply (QuotientGroup.eq_one_iff _).mp
    apply model.injective
    change model (QuotientGroup.mk' N (delta.val^2))=model 1
    rw [map_pow,map_pow,map_one]
    apply Prod.ext
    · change (model (QuotientGroup.mk' N delta.val)).1^2=1
      rw [hdeltaDiagonal]
      exact signGenerator_square
    · change (model (QuotientGroup.mk' N delta.val)).2^2=1
      rw [hB delta,one_pow]
  let cN : N := ⟨c.val,hcN⟩
  let uN : N := ⟨u.val,huN⟩
  let d2N : N := ⟨delta.val^2,hd2N⟩
  let q : A→*C2 := (MonoidHom.fst C2 (Cf f)).comp
    (model.toMonoidHom.comp (QuotientGroup.mk' N))
  have hqN (n : N) : q n.val=1 := by
    change (model (QuotientGroup.mk' N n.val)).1=1
    have hn : QuotientGroup.mk' N n.val=1 := (QuotientGroup.eq_one_iff _).mpr n.property
    rw [hn,map_one]
    rfl
  have hqd : orderOf (q delta.val)=2 := by
    change orderOf (model (QuotientGroup.mk' N delta.val)).1=2
    rw [hdeltaDiagonal]
    exact (orderOf_ofAdd_eq_addOrderOf (1 : ZMod 2)).trans (ZMod.addOrderOf_one 2)
  have hnormalgen := E7MixedOriginalNormalGeneratorsR49.original_normal_generated
    N B hNB cN uN delta hd2N q hqN hqd hbasewords
  have hQd2 : Q d2N.val=root (2*(p-1))^2 := by
    simpa only [pow_zero,pow_one,one_mul,mul_one] using hmono 0 0 2 0
  obtain ⟨line,hline,hfield⟩ :=
    E7MixedOriginalNormalCoefficientFieldR49.original_coefficient_normal_field
      N (finiteCocycle N f hf model) iota Q Y hY cN uN d2N hnormalgen
      nB p hp hcoprime hetaB hQc hQu hQd2
  exact ⟨Q,Y,line,hQ1,hQmul,hmono,hY,hline,hfield⟩

set_option pp.maxSteps 20000 in
#check exists_same_lower_package
end Feit.E7MixedOriginalLowerPackageR49
