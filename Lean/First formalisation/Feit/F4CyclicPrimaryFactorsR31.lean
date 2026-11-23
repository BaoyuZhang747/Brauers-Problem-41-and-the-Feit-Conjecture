import Feit.CyclicAutomorphismRepresentationR14
import Mathlib.GroupTheory.Complement
import Mathlib.Data.Nat.Prime.Basic

/-! The two primary factors of the SAME original cyclic automorphism quotient.
The actual generator and its two literal powers determine the subgroups.
Only native order/cardinality/complement results are used. No character,
extension, source recognition or chosen complement is an input. -/

noncomputable section
namespace Feit.F4CyclicPrimaryFactorsR31

variable {E : Type*} [Group E] [Finite E]

def twoPart (g : E) (b : ℕ) : Subgroup E := Subgroup.zpowers (g ^ b)

def oddPart (g : E) (a : ℕ) : Subgroup E := Subgroup.zpowers (g ^ (2 ^ (a + 1)))

theorem factor_order (f a b : ℕ) (hf : f = 2 ^ a * b) :
    2 * f = 2 ^ (a + 1) * b := by
  rw [hf, pow_succ]
  ac_rfl

theorem two_order (g : E) (a b : ℕ) (hb : Odd b)
    (horder : orderOf g = 2 ^ (a + 1) * b) :
    orderOf (g ^ b) = 2 ^ (a + 1) := by
  have hbpos : 0 < b := by rcases hb with ⟨k, hk⟩; omega
  have hdiv : b ∣ orderOf g := ⟨2 ^ (a + 1), by rw [horder]; ac_rfl⟩
  rw [orderOf_pow_of_dvd (Nat.ne_of_gt hbpos) hdiv, horder,
    Nat.mul_div_cancel _ hbpos]

theorem odd_order (g : E) (a b : ℕ)
    (horder : orderOf g = 2 ^ (a + 1) * b) :
    orderOf (g ^ (2 ^ (a + 1))) = b := by
  have hm : 0 < 2 ^ (a + 1) := pow_pos (by decide) _
  have hdiv : 2 ^ (a + 1) ∣ orderOf g := ⟨b, horder⟩
  rw [orderOf_pow_of_dvd (Nat.ne_of_gt hm) hdiv, horder,
    Nat.mul_div_cancel_left _ hm]

theorem two_card (g : E) (a b : ℕ) (hb : Odd b)
    (horder : orderOf g = 2 ^ (a + 1) * b) :
    Nat.card (twoPart g b) = 2 ^ (a + 1) := by
  rw [twoPart, Nat.card_zpowers, two_order g a b hb horder]

theorem odd_card (g : E) (a b : ℕ)
    (horder : orderOf g = 2 ^ (a + 1) * b) :
    Nat.card (oddPart g a) = b := by
  rw [oddPart, Nat.card_zpowers, odd_order g a b horder]

theorem factors_complement (g : E) (a b : ℕ) (hb : Odd b)
    (hgen : Subgroup.zpowers g = ⊤)
    (horder : orderOf g = 2 ^ (a + 1) * b) :
    (twoPart g b).IsComplement' (oddPart g a) := by
  have hcard : Nat.card E = 2 ^ (a + 1) * b :=
    (orderOf_eq_card_of_zpowers_eq_top hgen).symm.trans horder
  apply Subgroup.isComplement'_of_coprime
  · rw [two_card g a b hb horder, odd_card g a b horder, hcard]
  · rw [two_card g a b hb horder, odd_card g a b horder]
    exact hb.coprime_two_left.pow_left (a + 1)

open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {G : Type*} [Group G] [Finite G]

/-- The actual quotient of the original semidirect product has these two
literal complementary factors, including b=1 and a=0. -/
theorem original_factors (phi : MulAut G) (f a b : ℕ)
    (hf : f = 2 ^ a * b) (hb : Odd b) (hphi : orderOf phi = 2 * f) :
    orderOf (generator phi ^ b) = 2 ^ (a + 1) ∧
    orderOf (generator phi ^ (2 ^ (a + 1))) = b ∧
    Nat.card (twoPart (generator phi) b) = 2 ^ (a + 1) ∧
    Nat.card (oddPart (generator phi) a) = b ∧
    (twoPart (generator phi) b).IsComplement' (oddPart (generator phi) a) := by
  have ho : orderOf (generator phi) = 2 ^ (a + 1) * b :=
    (generator_order phi).trans (hphi.trans (factor_order f a b hf))
  have hg : Subgroup.zpowers (generator phi) = ⊤ := generator_spans_top phi
  exact ⟨two_order _ a b hb ho, odd_order _ a b ho, two_card _ a b hb ho,
    odd_card _ a b ho, factors_complement _ a b hb hg ho⟩

/-- The same pure outer lift used in the two-part preimage has mth power one. -/
theorem original_two_power (phi : MulAut G) (f a b : ℕ)
    (hf : f = 2 ^ a * b) (hphi : orderOf phi = 2 * f) :
    (generatorElement phi ^ b) ^ (2 ^ (a + 1)) = 1 := by
  have hp := congrArg Subtype.val (powerElement_eq_one phi)
  change generatorElement phi ^ orderOf (generator phi) = 1 at hp
  rw [generator_order, hphi, factor_order f a b hf] at hp
  rw [← pow_mul, Nat.mul_comm b]
  exact hp

end Feit.F4CyclicPrimaryFactorsR31
