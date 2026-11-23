import Feit.LinearNoGraphGeneratorR6
import Feit.UnitaryNoGraphGeneratorR6
import Feit.FormalGraphFieldPowersR6

/-! Actual subgroup generators and their unrestricted graph/field word powers.
Application to algebraic-group endomorphisms still requires the genuine
commuting graph and field maps; no Steinberg or outer-description input occurs. -/
noncomputable section
namespace Feit.NoPureGraphWordRealizationR6

variable {M : Type*} [Monoid M]

theorem linear_iteration (gamma phi : M) (hgamma : gamma^2=1) (hcomm : Commute gamma phi)
    (d k r f : ℕ) (he : Even (d*r)) (hkr : k*r=f) :
    (gamma^d*phi^k)^r=phi^f := by
  have hg : gamma^(d*r)=1 := by
    obtain ⟨s,hs⟩ := he
    rw [hs,←two_mul,pow_mul,hgamma,one_pow]
  calc
    (gamma^d*phi^k)^r = gamma^(d*r)*phi^(k*r) := by
      rw [(hcomm.pow_pow d k).mul_pow]
      simp only [←pow_mul]
    _ = phi^f := by rw [hg,hkr,one_mul]

theorem unitary_iteration (gamma phi : M) (hgamma : gamma^2=1) (hcomm : Commute gamma phi)
    (k r f : ℕ) (hr : Odd r) (hkr : k*r=f) :
    (gamma*phi^k)^r=gamma*phi^f := by
  have hg : gamma^r=gamma := by
    obtain ⟨s,hs⟩ := hr
    rw [hs,pow_add,pow_mul,hgamma,one_pow,pow_one,one_mul]
  rw [(hcomm.pow_right k).mul_pow,hg,←pow_mul,hkr]

theorem unitary_unique_graph (f : ℕ) (hf : 0<f) (x : UnitaryNoGraphOrderR6.Outer f)
    (hx : x^2=1) (hxne : x≠1) : x=UnitaryNoGraphOrderR6.graph f := by
  letI : NeZero (2*f) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hf)⟩
  have hp : x.toAdd+x.toAdd=0 := by
    have hh := congrArg Multiplicative.toAdd hx
    simpa only [toAdd_pow,toAdd_one,two_nsmul] using hh
  have hi : -x.toAdd=x.toAdd := neg_eq_iff_add_eq_zero.mpr hp
  rcases (ZMod.neg_eq_self_iff x.toAdd).mp hi with hz | hz
  · exact False.elim (hxne (Multiplicative.ext hz))
  · have hv : x.toAdd.val=f := by omega
    rw [UnitaryNoGraphOrderR6.graph_coordinate]
    apply Multiplicative.ext
    change x.toAdd=(f:ZMod (2*f))
    rw [←ZMod.natCast_zmod_val x.toAdd,hv]

theorem linear_generator (f : ℕ) (hf : 0<f)
    (E : Subgroup (LinearGraphFieldWordsR6.Outer f)) (hno : LinearGraphFieldWordsR6.graph f∉E) :
    ∃ d k r : ℕ, d≤1 ∧ 0<k ∧ 0<r ∧ k∣f ∧ r=f/k ∧ k*r=f ∧
      E=Subgroup.zpowers (LinearGraphFieldWordsR6.word f d k) ∧
      orderOf (LinearGraphFieldWordsR6.word f d k)=r ∧ Even (d*r) ∧
      FormalGraphFieldPowersR6.word d k^r=FormalGraphFieldPowersR6.word 0 f := by
  letI : NeZero f := ⟨Nat.ne_of_gt hf⟩
  obtain ⟨d,hd,hE,ho,he⟩ := LinearNoGraphGeneratorR6.generator f hf E hno
  obtain ⟨hk,hkd,hkr,hr⟩ := LinearNoGraphGeneratorR6.step_relations f hf E hno
  exact ⟨d,f/Nat.card E,Nat.card E,hd,hk,Nat.card_pos,hkd,hr.symm,hkr,hE,ho,he,
    FormalGraphFieldPowersR6.linear_power _ _ _ _ he hkr⟩

theorem unitary_generator (f : ℕ) (hf : 0<f)
    (E : Subgroup (UnitaryNoGraphOrderR6.Outer f)) (hno : UnitaryNoGraphOrderR6.graph f∉E) :
    ∃ k r : ℕ, 0<k ∧ 0<r ∧ Odd r ∧ r∣f ∧ k=f/r ∧ k*r=f ∧
      E=Subgroup.zpowers (UnitaryNoGraphOrderR6.field f^(k*(r+1))) ∧
      UnitaryNoGraphOrderR6.graph f*UnitaryNoGraphOrderR6.field f^k=
        UnitaryNoGraphOrderR6.field f^(k*(r+1)) ∧
      Nat.Coprime ((r+1)/2) r ∧
      FormalGraphFieldPowersR6.word 1 k^r=FormalGraphFieldPowersR6.word 1 f := by
  letI : NeZero (2*f) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hf)⟩
  obtain ⟨hk,_,hkr,_,hc⟩ := UnitaryNoGraphOrderR6.step_relations f hf E hno
  have hr := UnitaryNoGraphOrderR6.subgroup_card_odd f hf E hno
  exact ⟨f/Nat.card E,Nat.card E,hk,Nat.card_pos,hr,
    UnitaryNoGraphOrderR6.subgroup_card_dvd f hf E hno,rfl,hkr,
    UnitaryNoGraphGeneratorR6.subgroup_eq_generator f hf E hno,
    UnitaryNoGraphGeneratorR6.graph_field_restriction f hf E hno,hc,
    FormalGraphFieldPowersR6.unitary_power _ _ _ hr hkr⟩

end Feit.NoPureGraphWordRealizationR6