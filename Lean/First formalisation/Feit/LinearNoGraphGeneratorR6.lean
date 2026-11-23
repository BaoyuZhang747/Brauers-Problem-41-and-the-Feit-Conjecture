import Feit.LinearGraphFieldWordsR6

/-! Canonical generators in the actual linear graph/field word model. -/
noncomputable section
namespace Feit.LinearNoGraphGeneratorR6
open Subgroup LinearGraphFieldWordsR6 CyclicSubgroupCanonicalGeneratorR6

theorem generator (f : ℕ) (hf : 0<f) (E : Subgroup (Outer f)) (hno : graph f∉E) :
    ∃ d : ℕ, d≤1 ∧ E=zpowers (word f d (f/Nat.card E)) ∧
      orderOf (word f d (f/Nat.card E))=Nat.card E ∧ Even (d*Nat.card E) := by
  letI : NeZero f := ⟨Nat.ne_of_gt hf⟩
  let q := fieldProjection f E
  have hq : Function.Injective q := fieldProjection_injective f E hno
  have hc : Nat.card q.range=Nat.card E :=
    (Nat.card_congr (MonoidHom.ofInjective hq).toEquiv).symm
  have hp : orderOf (Multiplicative.ofAdd (1:ZMod f))=Nat.card (Cyclic f) := by
    change orderOf (Multiplicative.ofAdd (1:ZMod f))=Nat.card (ZMod f)
    rw [Nat.card_zmod,cyclic_order]
  have hm := canonical_generator_mem (Cyclic f) (Multiplicative.ofAdd (1:ZMod f)) hp q.range
  have ho := canonical_generator_order (Cyclic f) (Multiplicative.ofAdd (1:ZMod f)) hp q.range
  change (Multiplicative.ofAdd (1:ZMod f))^(Nat.card (ZMod f)/Nat.card q.range)∈q.range at hm
  rw [Nat.card_zmod,hc] at hm
  change orderOf ((Multiplicative.ofAdd (1:ZMod f))^(Nat.card (ZMod f)/Nat.card q.range))=Nat.card q.range at ho
  rw [Nat.card_zmod,hc] at ho
  obtain ⟨x,hx⟩ := hm
  have hox : orderOf x.val=Nat.card E := by
    calc
      orderOf x.val = orderOf x := orderOf_injective E.subtype Subtype.coe_injective x
      _ = orderOf (q x) := (orderOf_injective q hq x).symm
      _ = Nat.card E := by rw [hx,ho]
  have hxgen : E=zpowers x.val := by
    symm
    apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr x.property)
    rw [Nat.card_zpowers,hox]
  have hs : x.val.2=Multiplicative.ofAdd ((f/Nat.card E:ℕ):ZMod f) := by
    change x.val.2=(Multiplicative.ofAdd (1:ZMod f))^(f/Nat.card E) at hx
    simpa only [←ofAdd_nsmul,nsmul_eq_mul,mul_one] using hx
  obtain ⟨d,hd,hfirst⟩ : ∃ d : ℕ, d≤1 ∧ x.val.1=Multiplicative.ofAdd (d:ZMod 2) := by
    rcases graph_coordinate_cases x.val.1 with h | h
    · exact ⟨0,by omega,h⟩
    · exact ⟨1,by omega,h⟩
  have he : x.val=word f d (f/Nat.card E) := by
    rw [word_coordinates]
    exact Prod.ext hfirst hs
  refine ⟨d,hd,?_,?_,?_⟩
  · simpa only [he] using hxgen
  · simpa only [he] using hox
  · have hv : x.val^(Nat.card E)=1 := congrArg Subtype.val (pow_card_eq_one' (x := x))
    have hfirstpow := congrArg Prod.fst hv
    change x.val.1^(Nat.card E)=1 at hfirstpow
    rw [hfirst] at hfirstpow
    have hh : (Multiplicative.ofAdd (1:ZMod 2))^(d*Nat.card E)=1 := by
      simpa only [←pow_mul,←ofAdd_nsmul,nsmul_eq_mul,mul_one,Nat.cast_mul,mul_comm] using hfirstpow
    have hh' := orderOf_dvd_of_pow_eq_one hh
    rw [cyclic_order] at hh'
    exact even_iff_two_dvd.mpr hh'

theorem step_relations (f : ℕ) (hf : 0<f) (E : Subgroup (Outer f)) (hno : graph f∉E) :
    0<f/Nat.card E ∧ f/Nat.card E ∣ f ∧
      (f/Nat.card E)*Nat.card E=f ∧ f/(f/Nat.card E)=Nat.card E := by
  letI : NeZero f := ⟨Nat.ne_of_gt hf⟩
  have hd := subgroup_card_dvd f E hno
  exact ⟨Nat.div_pos (Nat.le_of_dvd hf hd) Nat.card_pos,
    Nat.div_dvd_of_dvd hd,Nat.div_mul_cancel hd,Nat.div_div_self hd (Nat.ne_of_gt hf)⟩

end Feit.LinearNoGraphGeneratorR6