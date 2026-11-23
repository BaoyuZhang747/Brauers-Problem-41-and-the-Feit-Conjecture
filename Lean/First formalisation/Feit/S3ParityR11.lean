import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Actual parity geometry for every subgroup of S3, without subgroup
classification or an assumption that its later action is faithful. -/
noncomputable section
namespace Feit.S3ParityR11

variable (Gamma : Subgroup (Equiv.Perm (Fin 3)))

def parity : Gamma →* ℤˣ := Equiv.Perm.sign.comp Gamma.subtype

def evenSubgroup : Subgroup Gamma := (parity Gamma).ker

instance : (evenSubgroup Gamma).Normal :=
  inferInstanceAs (MonoidHom.ker _).Normal

def evenEmbedding : evenSubgroup Gamma →* alternatingGroup (Fin 3) :=
  (Gamma.subtype.comp (evenSubgroup Gamma).subtype).codRestrict _
    (fun x => x.property)

theorem evenEmbedding_injective : Function.Injective (evenEmbedding Gamma) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : alternatingGroup (Fin 3) => z.val) h

theorem even_card_dvd_three : Nat.card (evenSubgroup Gamma) ∣ 3 := by
  have h := Subgroup.card_dvd_of_injective (evenEmbedding Gamma)
    (evenEmbedding_injective Gamma)
  norm_num [nat_card_alternatingGroup] at h ⊢
  exact h

instance : IsCyclic (evenSubgroup Gamma) :=
  isCyclic_of_card_dvd_prime (even_card_dvd_three Gamma)

theorem even_card_odd : Odd (Nat.card (evenSubgroup Gamma)) := by
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp
    (even_card_dvd_three Gamma) with h | h <;> rw [h] <;> decide

def quotientEquivRange : Gamma ⧸ evenSubgroup Gamma ≃* (parity Gamma).range :=
  QuotientGroup.quotientKerEquivRange (parity Gamma)

theorem quotient_card_dvd_two : Nat.card (Gamma ⧸ evenSubgroup Gamma) ∣ 2 := by
  rw [Nat.card_congr (quotientEquivRange Gamma).toEquiv]
  have h := Subgroup.card_subgroup_dvd_card (parity Gamma).range
  simpa [Nat.card_eq_fintype_card] using h

instance : IsCyclic (Gamma ⧸ evenSubgroup Gamma) :=
  isCyclic_of_card_dvd_prime (quotient_card_dvd_two Gamma)

theorem odd_element_square (g : Gamma) (hg : parity Gamma g ≠ 1) : g ^ 2 = 1 := by
  have h : ∀ p : Equiv.Perm (Fin 3), Equiv.Perm.sign p ≠ 1 → p ^ 2 = 1 := by
    decide
  exact Subtype.ext (h g.val hg)

theorem odd_element_order (g : Gamma) (hg : parity Gamma g ≠ 1) : orderOf g = 2 := by
  apply orderOf_eq_prime (odd_element_square Gamma g hg)
  intro h
  apply hg
  rw [h, map_one]

theorem odd_zpowers_card (g : Gamma) (hg : parity Gamma g ≠ 1) :
    Nat.card (Subgroup.zpowers g) = 2 := by
  rw [Nat.card_zpowers, odd_element_order Gamma g hg]

end Feit.S3ParityR11
