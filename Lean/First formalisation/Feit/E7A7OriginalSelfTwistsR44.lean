import Feit.B3OriginalJordanTwistR44
import Feit.CyclicRestrictionCountsR4
import Feit.EndomorphismFixedPeriodR11

/-! Original A7 restriction count. The actual dual scalar map sends a
central scalar c to c^2, so any quotient selftwist has scalar 1 or -1.
The same rational component representative and fixed uniform label supply
the nontrivial selftwist. The retained cyclic Clifford count then gives
exactly two actual constituents, with multiplicity one. No selftwist count,
two-constituent restriction, or pair conclusion is supplied as an input.
The dual scalar/quotient-line equivalence and twist-to-parameter conjugacy
are precise regular-embedding/Jordan source inputs, on the same parameter. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7A7OriginalSelfTwistsR44
open B3OriginalJordanTwistR44 EndomorphismFixedPeriodR11

variable {K D U W I : Type*} {H : Type}
  [Field K] [Group D] [Group H] [Finite H]
  [Group U] [Finite U] [Group W]
  (iota : Kˣ →* D) (sigma : MulAut Kˣ) (F : MulAut D) (s : D)
  (M : Subgroup H) [M.Normal]
  (J : JordanSource (U := U) (W := W) (I := I) iota sigma F s M)
  (label : I)

def minus (hminus : sigma (-1) = -1) : fixed sigma.toMonoidHom 1 := ⟨-1, hminus⟩

variable (hminus : sigma (-1) = -1)
  (lineEquiv : fixed sigma.toMonoidHom 1 ≃* (H ⧸ M →* ℂˣ))
  (hline : ∀ c : fixed sigma.toMonoidHom 1,
    J.quotientLine c.val c.property = lineEquiv c)
  (norm : D →* Kˣ) (hnorm : ∀ c : Kˣ, norm (iota c) = c ^ 2)
  (hclass : ∀ c : fixed sigma.toMonoidHom 1,
    (J.character s label).twist ((lineEquiv c).comp (QuotientGroup.mk' M)) =
      J.character s label → ∃ g : D, g * (iota c.val * s) * g⁻¹ = s)
  (n0 : D) (hn0 : F n0 = n0) (hswap : n0 * s * n0⁻¹ = iota (-1) * s)

include hnorm in
/-- The dual scalar square is forced by the actual parameter conjugacy. -/
theorem scalar_square_of_conjugacy (c : Kˣ) (g : D)
    (hg : g * (iota c * s) * g⁻¹ = s) : c ^ 2 = 1 := by
  have he : norm (g * (iota c * s) * g⁻¹) = c ^ 2 * norm s := by
    simp only [map_mul, map_inv, hnorm]
    simp [mul_comm, mul_left_comm, mul_assoc]
  have hm : c ^ 2 * norm s = 1 * norm s := by
    calc
      _ = norm (g * (iota c * s) * g⁻¹) := he.symm
      _ = norm s := congrArg norm hg
      _ = 1 * norm s := (one_mul _).symm
  exact mul_right_cancel hm

include hnorm hclass in
theorem self_twist_scalar_square (c : fixed sigma.toMonoidHom 1)
    (hc : (J.character s label).twist ((lineEquiv c).comp (QuotientGroup.mk' M)) =
      J.character s label) : c.val ^ 2 = 1 := by
  obtain ⟨g, hg⟩ := hclass c hc
  exact scalar_square_of_conjugacy iota s norm hnorm c.val g hg

include hline hn0 hswap in
theorem minus_self_twist :
    (J.character s label).twist
      ((lineEquiv (minus sigma hminus)).comp (QuotientGroup.mk' M)) = J.character s label := by
  have hlabel : J.conjugationLabel s n0 label = label := by
    simpa only [Nat.mul_zero, zero_add, pow_one] using
      conjugation_label_fixed iota sigma F s M J 0 n0 hn0
        ⟨-1, hminus, by simpa only [Nat.mul_zero, zero_add, pow_one] using hswap⟩ label
  have hcent := central_label_fixed iota sigma F s M J (-1) hminus label
  have hchar := J.conjugation_character s n0 hn0 label
  rw [hswap, hlabel] at hchar
  apply Irr.ext
  intro h
  have hv := J.central_character (-1) hminus label h
  rw [hcent] at hv
  have hl := hline (minus sigma hminus)
  change J.quotientLine (-1) hminus = lineEquiv (minus sigma hminus) at hl
  rw [hl] at hv
  rw [Irr.twist_apply]
  exact hv.symm.trans (congrArg (fun chi : Irr H => chi h) hchar)

include hminus hline hnorm hclass hn0 hswap in
theorem self_twist_iff (c : fixed sigma.toMonoidHom 1) :
    (J.character s label).twist ((lineEquiv c).comp (QuotientGroup.mk' M)) =
      J.character s label ↔ c = 1 ∨ c = minus sigma hminus := by
  constructor
  · intro hc
    have hs := self_twist_scalar_square iota sigma F s M J label lineEquiv norm hnorm hclass c hc
    have hv : (c.val : K) ^ 2 = 1 := congrArg Units.val hs
    rcases sq_eq_one_iff.mp hv with h | h
    · exact Or.inl (Subtype.ext (Units.ext h))
    · exact Or.inr (Subtype.ext (Units.ext h))
  · rintro (rfl | rfl)
    · apply Irr.ext
      intro h
      simp only [map_one, Irr.twist_apply, MonoidHom.comp_apply, MonoidHom.one_apply,
        Units.val_one, one_mul]
    · exact minus_self_twist iota sigma F s M J label hminus lineEquiv hline n0 hn0 hswap

include hminus hline hnorm hclass hn0 hswap in
theorem self_twists_card (hodd : (-1 : K) ≠ 1) :
    Nat.card {ell : H ⧸ M →* ℂˣ //
      (J.character s label).twist (ell.comp (QuotientGroup.mk' M)) = J.character s label} = 2 := by
  let A := {c : fixed sigma.toMonoidHom 1 // c = 1 ∨ c = minus sigma hminus}
  have hiff := self_twist_iff iota sigma F s M J label hminus lineEquiv hline
    norm hnorm hclass n0 hn0 hswap
  let E : A ≃ {ell : H ⧸ M →* ℂˣ //
      (J.character s label).twist (ell.comp (QuotientGroup.mk' M)) = J.character s label} := {
    toFun := fun c => ⟨lineEquiv c.val, (hiff c.val).mpr c.property⟩
    invFun := fun ell => ⟨lineEquiv.symm ell.val, (hiff _).mp (by
      simpa only [lineEquiv.apply_symm_apply] using ell.property)⟩
    left_inv := fun c => Subtype.ext (lineEquiv.symm_apply_apply c.val)
    right_inv := fun ell => Subtype.ext (lineEquiv.apply_symm_apply ell.val) }
  rw [← Nat.card_congr E]
  apply Nat.card_eq_two_iff.mpr
  refine ⟨⟨1, Or.inl rfl⟩, ⟨minus sigma hminus, Or.inr rfl⟩, ?_, ?_⟩
  · intro he
    apply hodd
    exact (congrArg (fun a : A => (a.val.val : K)) he).symm
  · ext c
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases c.property with hc | hc
    · exact Or.inl (Subtype.ext hc)
    · exact Or.inr (Subtype.ext hc)

include hminus hline hnorm hclass hn0 hswap in
/-- Exactly two actual constituents of each selected original regular
character, using the already proved cyclic Clifford count. -/
theorem original_constituents_card [IsCyclic (H ⧸ M)] (hodd : (-1 : K) ≠ 1) :
    Nat.card {rho : Irr M // Irr.LiesAbove M.subtype rho (J.character s label)} = 2 := by
  rw [CyclicRestrictionCountsR4.constituents_card_eq_selftwists_card]
  exact self_twists_card iota sigma F s M J label hminus lineEquiv hline
    norm hnorm hclass n0 hn0 hswap hodd

end Feit.E7A7OriginalSelfTwistsR44
