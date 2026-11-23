import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient

/-! The last cubic-character contradiction on the actual unit group.
The proof only uses Lagrange and the kernel/image cardinality identity;
it does not require a new construction of finite cyclic groups. -/
set_option Elab.async false
namespace Feit.E8CubicUnitCharacterR51

theorem cubic_character_nontrivial_on_thirty
    {G H : Type*} [Group G] [Finite G] [Group H]
    (b : G →* H) (hcubic : ∀ g, b g ^ 3 = 1)
    (hne : ∃ g, b g ≠ 1) (hcard : ¬ 9 ∣ Nat.card G)
    (x : G) (hx : orderOf x = 30) : b x ≠ 1 := by
  intro hbx
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let xker : b.ker := ⟨x, hbx⟩
  have horder : orderOf xker = 30 := (Subgroup.orderOf_coe xker).symm.trans hx
  have hk : 3 ∣ Nat.card b.ker := by
    have h := orderOf_dvd_natCard xker
    rw [horder] at h
    exact (by decide : 3 ∣ 30).trans h
  obtain ⟨y, hy⟩ := hne
  let yrange : b.range := ⟨b y, ⟨y, rfl⟩⟩
  have hyr : yrange ≠ 1 := by
    intro h
    exact hy (congrArg Subtype.val h)
  have hycube : yrange ^ 3 = 1 := by
    apply Subtype.ext
    exact hcubic y
  have ho : orderOf yrange = 3 := orderOf_eq_prime hycube hyr
  have hr : 3 ∣ Nat.card b.range := by
    simpa only [ho] using orderOf_dvd_natCard yrange
  apply hcard
  have he : Nat.card b.ker * Nat.card b.range = Nat.card G := by
    simpa only [Subgroup.index_ker] using b.ker.card_mul_index
  rw [← he]
  exact mul_dvd_mul hk hr

theorem original_prime_unit_character
    {ell : ℕ} (hell : ell.Prime) (hthree : ¬ 9 ∣ ell - 1)
    {H : Type*} [Group H] (b : (ZMod ell)ˣ →* H)
    (hcubic : ∀ g, b g ^ 3 = 1) (hne : ∃ g, b g ≠ 1)
    (Q : (ZMod ell)ˣ) (hQ : orderOf Q = 30) : b Q ≠ 1 := by
  letI : NeZero ell := ⟨hell.ne_zero⟩
  apply cubic_character_nontrivial_on_thirty b hcubic hne _ Q hQ
  simpa only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime hell] using hthree

end Feit.E8CubicUnitCharacterR51
