import Feit.CyclicSubgroupCanonicalGeneratorR6
import Mathlib.Data.Nat.Prime.Basic
import Lean.Elab.Tactic.Omega

/-! The unitary finite word group C_(2f), with its actual pure graph involution.
No assertion identifies these words with a rational Steinberg map. -/
noncomputable section
namespace Feit.UnitaryNoGraphOrderR6
open Subgroup CyclicSubgroupCanonicalGeneratorR6

abbrev Outer (f : ℕ) := Multiplicative (ZMod (2*f))
def field (f : ℕ) : Outer f := Multiplicative.ofAdd 1
def graph (f : ℕ) : Outer f := field f^f

theorem field_order (f : ℕ) : orderOf (field f)=2*f := ZMod.addOrderOf_one (2*f)

theorem graph_coordinate (f : ℕ) : graph f=Multiplicative.ofAdd (f:ZMod (2*f)) := by
  simp [graph,field,←ofAdd_nsmul,nsmul_eq_mul]

theorem graph_order (f : ℕ) (hf : 0<f) : orderOf (graph f)=2 := by
  letI : NeZero (2*f) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hf)⟩
  rw [graph,orderOf_pow,field_order,Nat.gcd_eq_right (dvd_mul_left f 2)]
  simpa only [Nat.mul_comm] using Nat.mul_div_cancel_left 2 hf

theorem subgroup_card_odd (f : ℕ) (hf : 0<f) (E : Subgroup (Outer f)) (hno : graph f∉E) :
    Odd (Nat.card E) := by
  letI : NeZero (2*f) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hf)⟩
  apply Nat.not_even_iff_odd.mp
  intro he
  have hp : graph f^(Nat.card E)=1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [graph_order f hf]
    exact he.two_dvd
  have hk : graph f∈(powMonoidHom (Nat.card E) : Outer f→*Outer f).ker := hp
  apply hno
  exact (congrArg (fun H : Subgroup (Outer f) => graph f∈H) (subgroup_eq_power_kernel (Outer f) E)).mpr hk

theorem subgroup_card_dvd (f : ℕ) (hf : 0<f) (E : Subgroup (Outer f)) (hno : graph f∉E) :
    Nat.card E∣f := by
  have hd := card_subgroup_dvd_card E
  change Nat.card E∣Nat.card (ZMod (2*f)) at hd
  rw [Nat.card_zmod] at hd
  exact (subgroup_card_odd f hf E hno).coprime_two_right.dvd_of_dvd_mul_left hd

theorem half_successor_coprime (r : ℕ) (hr : Odd r) : Nat.Coprime ((r+1)/2) r := by
  have hh : 2*((r+1)/2)=r+1 := by
    obtain ⟨s,hs⟩ := hr
    omega
  apply Nat.Coprime.of_dvd_left (dvd_mul_left ((r+1)/2) 2)
  rw [hh]
  simp

theorem step_relations (f : ℕ) (hf : 0<f) (E : Subgroup (Outer f)) (hno : graph f∉E) :
    0<f/Nat.card E ∧ f/Nat.card E∣f ∧ (f/Nat.card E)*Nat.card E=f ∧
      f/(f/Nat.card E)=Nat.card E ∧ Nat.Coprime ((Nat.card E+1)/2) (Nat.card E) := by
  letI : NeZero (2*f) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hf)⟩
  have hd := subgroup_card_dvd f hf E hno
  exact ⟨Nat.div_pos (Nat.le_of_dvd hf hd) Nat.card_pos,Nat.div_dvd_of_dvd hd,
    Nat.div_mul_cancel hd,Nat.div_div_self hd (Nat.ne_of_gt hf),
    half_successor_coprime _ (subgroup_card_odd f hf E hno)⟩

end Feit.UnitaryNoGraphOrderR6