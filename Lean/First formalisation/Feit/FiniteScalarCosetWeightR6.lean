import Feit.ScalarLabelWeightedSupportR6

/-! Count a literal scalar coset inside the actual finite fixed torus.
The subgroup is the actual finite group, so its cardinal is not an input. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.FiniteScalarCosetWeightR6
open FiniteTorusCharacterFourierR3

variable {L : Type*} [Field L] (phi : MulAut Lˣ) (d : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _

theorem indicator_sum (H : Subgroup Lˣ) [Finite H] (c : Lˣ)
    (hinc : ∀ x : Lˣ, c⁻¹*x ∈ H → x ∈ fixedTorus phi d) (m : ℕ) :
    (∑ x : fixedTorus phi d, if c⁻¹*x.val ∈ H then m else 0)=Nat.card H*m := by
  letI : Fintype H := Fintype.ofFinite _
  let e : H → fixedTorus phi d := fun x => ⟨c*x.val,hinc _ (by simpa using x.property)⟩
  have heinj : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    exact mul_left_cancel (congrArg Subtype.val h)
  have he := Fintype.sum_of_injective e heinj (fun _ : H => m)
    (fun x => if c⁻¹*x.val ∈ H then m else 0)
    (by
      intro x hx
      apply if_neg
      intro hm
      apply hx
      exact ⟨⟨c⁻¹*x.val,hm⟩,Subtype.ext (by simp [e])⟩)
    (by
      intro x
      dsimp [e]
      rw [if_pos (by simpa using x.property)])
  rw [← he]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id]

theorem cosets_disjoint (H : Subgroup Lˣ) (c e : Lˣ) (hne : c⁻¹*e ∉ H)
    (x : Lˣ) (hc : c⁻¹*x ∈ H) : e⁻¹*x ∉ H := by
  intro he
  apply hne
  have h := H.mul_mem hc (H.inv_mem he)
  simpa [mul_assoc] using h

end Feit.FiniteScalarCosetWeightR6
