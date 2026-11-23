import Feit.CyclicAutomorphismAmbient
import Mathlib.Tactic.Group

/-! The literal index-two split extension in the 2.G2(4) table is identified
with the cyclic-automorphism ambient used by the fixed-character argument.
The embedding, outer involution, and automorphism are the prescribed ones. -/

noncomputable section
namespace Feit.DoubleCoverOriginalAmbientR37
open CyclicAutomorphismAmbient

variable {N Ω : Type*} [Group N] [Group Ω]

theorem induced_square (j : N →* Ω) (hj : Function.Injective j)
    (γ : MulAut N) (t : Ω) (ht : t ^ 2 = 1)
    (hc : ∀ n, j (γ n) = t * j n * t⁻¹) : γ ^ 2 = 1 := by
  ext n
  apply hj
  change j (γ (γ n)) = j n
  rw [hc, hc]
  calc
    t * (t * j n * t⁻¹) * t⁻¹ = t ^ 2 * j n * (t ^ 2)⁻¹ := by simp only [pow_two, mul_inv_rev, mul_assoc]
    _ = j n := by rw [ht]; simp

variable (γ : MulAut N) (hγ2 : γ ^ 2 = 1) (hγ1 : γ ≠ 1)

include hγ2 hγ1 in
private theorem generator_order_two : orderOf (generatorAut γ) = 2 := by
  change orderOf (⟨γ, Subgroup.mem_zpowers γ⟩ : Subgroup.zpowers γ) = 2
  rw [Subgroup.orderOf_mk]
  exact orderOf_eq_prime hγ2 hγ1

private theorem generator_spans_right (a : Subgroup.zpowers γ) :
    a ∈ Subgroup.zpowers (generatorAut γ) := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp a.property
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩

include hγ2 hγ1 in
private theorem right_cases (a : Subgroup.zpowers γ) :
    a = 1 ∨ a = generatorAut γ := by
  have hcard : Nat.card (Subgroup.zpowers γ) = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime hγ2 hγ1
  have hne : generatorAut γ ≠ 1 := by
    intro he
    exact hγ1 (congrArg Subtype.val he)
  obtain ⟨q, _, hq⟩ := (Nat.card_eq_two_iff' (1 : Subgroup.zpowers γ)).mp hcard
  by_cases ha : a = 1
  · exact Or.inl ha
  · exact Or.inr ((hq a ha).trans (hq (generatorAut γ) hne).symm)

variable (t : Ω) (ht : t ^ 2 = 1)

private def rightMap : Subgroup.zpowers γ →* Ω :=
  monoidHomOfForallMemZpowers (g' := t) (generator_spans_right γ)
    (by rw [generator_order_two γ hγ2 hγ1]; exact orderOf_dvd_of_pow_eq_one ht)

private theorem rightMap_generator : rightMap γ hγ2 hγ1 t ht (generatorAut γ) = t :=
  monoidHomOfForallMemZpowers_apply_gen _ _

variable (j : N →* Ω) (hc : ∀ n, j (γ n) = t * j n * t⁻¹)

private def toOriginal : Ambient γ →* Ω :=
  SemidirectProduct.lift j (rightMap γ hγ2 hγ1 t ht) (by
    intro a
    ext n
    rcases right_cases γ hγ2 hγ1 a with rfl | rfl
    · simp
    · change j (γ n) = rightMap γ hγ2 hγ1 t ht (generatorAut γ) * j n *
        (rightMap γ hγ2 hγ1 t ht (generatorAut γ))⁻¹
      rw [rightMap_generator]
      exact hc n)

private theorem toOriginal_apply (a : Ambient γ) :
    toOriginal γ hγ2 hγ1 t ht j hc a = j a.left * rightMap γ hγ2 hγ1 t ht a.right := rfl

private theorem toOriginal_inl (n : N) :
    toOriginal γ hγ2 hγ1 t ht j hc (SemidirectProduct.inl n) = j n := by
  simp [toOriginal]

private theorem toOriginal_generator :
    toOriginal γ hγ2 hγ1 t ht j hc (SemidirectProduct.inr (generatorAut γ)) = t := by
  simp only [toOriginal, SemidirectProduct.lift_inr, rightMap_generator]

private theorem toOriginal_injective (hj : Function.Injective j) (hout : t ∉ j.range) :
    Function.Injective (toOriginal γ hγ2 hγ1 t ht j hc) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro a ha
  have hm : j a.left * rightMap γ hγ2 hγ1 t ht a.right = 1 := ha
  rcases right_cases γ hγ2 hγ1 a.right with hr | hr
  · rw [hr, map_one, mul_one] at hm
    have hl : a.left = 1 := hj (hm.trans (map_one j).symm)
    exact SemidirectProduct.ext hl hr
  · rw [hr, rightMap_generator] at hm
    have he : t = j (a.left⁻¹) := by
      apply mul_left_cancel (a := j a.left)
      simpa only [map_inv, mul_inv_cancel] using hm
    exact (hout ⟨a.left⁻¹, he.symm⟩).elim

private theorem toOriginal_surjective [j.range.Normal]
    (hindex : Nat.card (Ω ⧸ j.range) = 2) (hout : t ∉ j.range) :
    Function.Surjective (toOriginal γ hγ2 hγ1 t ht j hc) := by
  intro x
  let q := QuotientGroup.mk' j.range
  by_cases hx : q x = 1
  · obtain ⟨n, hn⟩ := (QuotientGroup.eq_one_iff x).mp hx
    exact ⟨SemidirectProduct.inl n, (toOriginal_inl γ hγ2 hγ1 t ht j hc n).trans hn⟩
  · have hqt : q t ≠ 1 := fun he => hout ((QuotientGroup.eq_one_iff t).mp he)
    obtain ⟨z, _, hz⟩ := (Nat.card_eq_two_iff' (1 : Ω ⧸ j.range)).mp hindex
    have hsame : q x = q t := (hz (q x) hx).trans (hz (q t) hqt).symm
    have hin : x * t⁻¹ ∈ j.range := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (x * t⁻¹) = 1
      rw [map_mul, map_inv, hsame, mul_inv_cancel]
    obtain ⟨n, hn⟩ := hin
    refine ⟨SemidirectProduct.inl n * SemidirectProduct.inr (generatorAut γ), ?_⟩
    rw [map_mul, toOriginal_inl, toOriginal_generator, hn]
    group

/-- An actual equivalence to the table's original overgroup, with no replacement
of its embedding or outer involution. -/
def equivalence (hj : Function.Injective j) [j.range.Normal]
    (hindex : Nat.card (Ω ⧸ j.range) = 2) (hout : t ∉ j.range) : Ambient γ ≃* Ω :=
  MulEquiv.ofBijective (toOriginal γ hγ2 hγ1 t ht j hc)
    ⟨toOriginal_injective γ hγ2 hγ1 t ht j hc hj hout,
      toOriginal_surjective γ hγ2 hγ1 t ht j hc hindex hout⟩

@[simp] theorem equivalence_inl (hj : Function.Injective j) [j.range.Normal]
    (hindex : Nat.card (Ω ⧸ j.range) = 2) (hout : t ∉ j.range) (n : N) :
    equivalence γ hγ2 hγ1 t ht j hc hj hindex hout (SemidirectProduct.inl n) = j n :=
  toOriginal_inl γ hγ2 hγ1 t ht j hc n

@[simp] theorem equivalence_generator (hj : Function.Injective j) [j.range.Normal]
    (hindex : Nat.card (Ω ⧸ j.range) = 2) (hout : t ∉ j.range) :
    equivalence γ hγ2 hγ1 t ht j hc hj hindex hout
      (SemidirectProduct.inr (generatorAut γ)) = t :=
  toOriginal_generator γ hγ2 hγ1 t ht j hc

end Feit.DoubleCoverOriginalAmbientR37
