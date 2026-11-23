import Feit.FiniteCyclicCarrierGeometry
import Feit.CyclicCentreInnerMatchedPairR12
import Mathlib.GroupTheory.Index

/-! The actual cyclic outsider in an index-two ambient group. An odd-order
prescribed value has the same field on the outsider and its square subgroup.
No splitting or outer involution is assumed. -/
noncomputable section
namespace Feit.TitsCyclicOutsideLinesR37
open FiniteCyclicCarrier

private theorem bot_valueField {E : Type*} [Group E] (c : ℂˣ) :
    valueField (⊥ : Subgroup E) 1 c = IntermediateField.adjoin ℚ {(c : ℂ)} := by
  have hone : characterField (fun _ : (⊥ : Subgroup E) => (1 : ℂ)) = ⊥ := by
    apply le_antisymm _ bot_le
    apply characterField_le_iff.mpr
    intro _
    exact (⊥ : IntermediateField ℚ ℂ).one_mem
  simpa only [valueField, MonoidHom.one_apply, Units.val_one, hone, bot_sup_eq]

theorem exists_line_on_actual_outsider
    {E : Type*} [Group E] [Finite E] (T : Subgroup E) [T.Normal]
    (hindex : T.index = 2) (h : E) (hout : h ∉ T)
    (hnonabelian : ¬ IsMulCommutative T)
    (m : ℕ) (hm : 0 < m) (c : ℂˣ) (hc : IsPrimitiveRoot (c : ℂ) m)
    (hdiv : m ∣ orderOf h) (hodd : Nat.Coprime 2 m) :
    ∃ Y : carrier (⊥ : Subgroup E) h →* ℂˣ,
      Y (generator (⊥ : Subgroup E) h) = c ∧
      characterField (fun g => (Y g : ℂ)) = cyclotomicField m ∧
      (alpha T (⊥ : Subgroup E) h Y).field = cyclotomicField m ∧
      T ⊔ carrier (⊥ : Subgroup E) h = ⊤ ∧
      T ⊓ carrier (⊥ : Subgroup E) h = Subgroup.zpowers (h ^ 2) ∧
      T ⊓ carrier (⊥ : Subgroup E) h < T := by
  have hqne : QuotientGroup.mk' T h ≠ 1 := by
    intro he
    exact hout ((QuotientGroup.eq_one_iff _).mp he)
  have hqcard : Nat.card (E ⧸ T) = 2 := hindex
  have hqorder : orderOf (QuotientGroup.mk' T h) = 2 := by
    have hd : orderOf (QuotientGroup.mk' T h) ∣ 2 := by
      rw [← hqcard]
      exact orderOf_dvd_natCard _
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with he | he
    · exact False.elim (hqne (orderOf_eq_one_iff.mp he))
    · exact he
  have hgen : Subgroup.zpowers (QuotientGroup.mk' T h) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hqorder, hqcard]
  have hinv (z : (⊥ : Subgroup E)) :
      (1 : (⊥ : Subgroup E) →* ℂˣ) (conjugationAction ⊥ h z) = 1 := rfl
  have hpower (j : ℕ) (hj : h ^ j ∈ (⊥ : Subgroup E)) :
      c ^ j = (1 : (⊥ : Subgroup E) →* ℂˣ) ⟨h ^ j, hj⟩ := by
    have hhj : h ^ j = 1 := Subgroup.mem_bot.mp hj
    obtain ⟨k, rfl⟩ := hdiv.trans (orderOf_dvd_iff_pow_eq_one.mpr hhj)
    have hp : c ^ m = 1 := Units.ext hc.pow_eq_one
    simp only [pow_mul, hp, one_pow, MonoidHom.one_apply]
  let Y := line (⊥ : Subgroup E) h 1 c hinv hpower
  have hYfield : characterField (fun g => (Y g : ℂ)) = cyclotomicField m := by
    rw [line_field, bot_valueField]
    exact (cyclotomicField_eq_adjoin_primitiveRoot hm hc).symm
  have halpha : (alpha T (⊥ : Subgroup E) h Y).field = cyclotomicField m := by
    rw [alpha_line_field T (⊥ : Subgroup E) h bot_le, hqorder, bot_valueField]
    apply (cyclotomicField_eq_adjoin_primitiveRoot hm _).symm
    simpa only [Units.val_pow_eq_pow_val] using hc.pow_of_coprime 2 hodd
  have hinter : T ⊓ carrier (⊥ : Subgroup E) h = Subgroup.zpowers (h ^ 2) := by
    rw [inf_comm, intersection (⊥ : Subgroup E) h T bot_le, hqorder]
    exact bot_sup_eq _
  have hproper : T ⊓ carrier (⊥ : Subgroup E) h < T := by
    apply lt_of_le_of_ne inf_le_left
    intro he
    apply hnonabelian
    refine ⟨⟨fun a b => ?_⟩⟩
    apply Subtype.ext
    have ha : (a : E) ∈ Subgroup.zpowers h := by
      have ha : (a : E) ∈ T ⊓ carrier (⊥ : Subgroup E) h := by
        rw [he]
        exact a.property
      have hcarrier : carrier (⊥ : Subgroup E) h = Subgroup.zpowers h := bot_sup_eq _
      exact hcarrier ▸ (show (a : E) ∈ carrier (⊥ : Subgroup E) h from ha.2)
    have hb : (b : E) ∈ Subgroup.zpowers h := by
      have hb : (b : E) ∈ T ⊓ carrier (⊥ : Subgroup E) h := by
        rw [he]
        exact b.property
      have hcarrier : carrier (⊥ : Subgroup E) h = Subgroup.zpowers h := bot_sup_eq _
      exact hcarrier ▸ (show (b : E) ∈ carrier (⊥ : Subgroup E) h from hb.2)
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hb
    change (a : E) * (b : E) = (b : E) * (a : E)
    rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm i j]
  exact ⟨Y, line_generator (⊥ : Subgroup E) h 1 c hinv hpower,
    hYfield, halpha, ambient_cover (⊥ : Subgroup E) h T hgen, hinter, hproper⟩

end Feit.TitsCyclicOutsideLinesR37
