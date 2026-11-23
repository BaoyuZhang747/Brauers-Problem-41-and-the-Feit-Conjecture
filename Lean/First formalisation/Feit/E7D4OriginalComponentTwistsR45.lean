import Feit.E7A7OriginalSelfTwistsR44
import Feit.CyclicRestrictionPacketsR5

/-! The actual nonidentity D4 component and original restriction packets.
Unlike the power inverter, this component need not fix every uniform label.
GM's component-equivariant Jordan choice is retained as the explicit
conjugation formula with the actual involution tau. The scalar formula and
same rational representative derive the minus twist; no quotient-twist or
constituent-count conclusion is an input. Compatibility with a separately
chosen canonical SV map is not asserted by this counting interface. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7D4OriginalComponentTwistsR45
attribute [local instance] Classical.propDecidable
open EndomorphismFixedPeriodR11 E7A7OriginalSelfTwistsR44

variable {K D I : Type*} {H : Type}
  [Field K] [Group D] [Group H] [Finite H]
  (iota : Kˣ →* D) (sigma : MulAut Kˣ) (F : MulAut D) (s : D)
  (M : Subgroup H) [M.Normal]
  (character : D → I → Irr H) (tau : I → I) (htau : Function.Involutive tau)
  (hJ : Function.Injective (character s))
  (hminus : sigma (-1) = -1)
  (lineEquiv : fixed sigma.toMonoidHom 1 ≃* (H ⧸ M →* ℂˣ))
  (norm : D →* Kˣ) (hnorm : ∀ c : Kˣ, norm (iota c) = c ^ 2)
  (hclass : ∀ c : fixed sigma.toMonoidHom 1, ∀ i j : I,
    (character s i).twist ((lineEquiv c).comp (QuotientGroup.mk' M)) =
      character s j → ∃ g : D, g * (iota c.val * s) * g⁻¹ = s)
  (nw : D) (hnw : F nw = nw) (hswap : nw * s * nw⁻¹ = iota (-1) * s)
  (hconjugation : F nw = nw → ∀ i,
    character (nw * s * nw⁻¹) (tau i) = character s i)
  (hcentral : ∀ i h,
    character (iota (-1) * s) i h =
      (lineEquiv (minus sigma hminus) (QuotientGroup.mk' M h) : ℂ) * character s i h)

include htau hnw hswap hconjugation hcentral in
theorem minus_twist (i : I) :
    (character s i).twist
      ((lineEquiv (minus sigma hminus)).comp (QuotientGroup.mk' M)) =
        character s (tau i) := by
  have hc := hconjugation hnw (tau i)
  rw [htau, hswap] at hc
  apply Irr.ext
  intro h
  rw [Irr.twist_apply]
  exact (hcentral i h).symm.trans (congrArg (fun chi : Irr H => chi h) hc)

include htau hJ hnorm hclass hnw hswap hconjugation hcentral in
theorem self_twist_iff (i : I) (c : fixed sigma.toMonoidHom 1) :
    (character s i).twist ((lineEquiv c).comp (QuotientGroup.mk' M)) = character s i ↔
      c = 1 ∨ (c = minus sigma hminus ∧ tau i = i) := by
  constructor
  · intro hc
    obtain ⟨g, hg⟩ := hclass c i i hc
    have hsq := scalar_square_of_conjugacy iota s norm hnorm c.val g hg
    have hv : (c.val : K) ^ 2 = 1 := congrArg Units.val hsq
    rcases sq_eq_one_iff.mp hv with h | h
    · exact Or.inl (Subtype.ext (Units.ext h))
    · have hm : c = minus sigma hminus := Subtype.ext (Units.ext h)
      refine Or.inr ⟨hm, ?_⟩
      rw [hm] at hc
      exact hJ ((minus_twist iota sigma F s M character tau htau hminus lineEquiv
        nw hnw hswap hconjugation hcentral i).symm.trans hc)
  · rintro (rfl | ⟨rfl, hi⟩)
    · apply Irr.ext
      intro h
      simp only [map_one, Irr.twist_apply, MonoidHom.comp_apply, MonoidHom.one_apply,
        Units.val_one, one_mul]
    · exact (minus_twist iota sigma F s M character tau htau hminus lineEquiv
        nw hnw hswap hconjugation hcentral i).trans (congrArg (character s) hi)

include htau hJ hnorm hclass hnw hswap hconjugation hcentral in
theorem quotient_twist_orbit (i j : I) (ell : H ⧸ M →* ℂˣ)
    (he : character s j = (character s i).twist (ell.comp (QuotientGroup.mk' M))) :
    j = i ∨ j = tau i := by
  let c := lineEquiv.symm ell
  have hc : (character s i).twist ((lineEquiv c).comp (QuotientGroup.mk' M)) = character s j := by
    simpa only [c, lineEquiv.apply_symm_apply] using he.symm
  obtain ⟨g, hg⟩ := hclass c i j hc
  have hsq := scalar_square_of_conjugacy iota s norm hnorm c.val g hg
  have hv : (c.val : K) ^ 2 = 1 := congrArg Units.val hsq
  rcases sq_eq_one_iff.mp hv with h | h
  · have hc1 : c = 1 := Subtype.ext (Units.ext h)
    rw [hc1] at hc
    have hh : character s i = character s j := by
      apply Irr.ext
      intro x
      have hx := congrArg (fun chi : Irr H => chi x) hc
      simpa only [map_one, Irr.twist_apply, MonoidHom.comp_apply, MonoidHom.one_apply,
        Units.val_one, one_mul] using hx
    exact Or.inl (hJ hh).symm
  · have hcm : c = minus sigma hminus := Subtype.ext (Units.ext h)
    rw [hcm] at hc
    have hh := (minus_twist iota sigma F s M character tau htau hminus lineEquiv
      nw hnw hswap hconjugation hcentral i).symm.trans hc
    exact Or.inr (hJ hh).symm

include htau hJ hnorm hclass hnw hswap hconjugation hcentral in
theorem self_twists_card (i : I) (hodd : (-1 : K) ≠ 1) :
    Nat.card {ell : H ⧸ M →* ℂˣ //
      (character s i).twist (ell.comp (QuotientGroup.mk' M)) = character s i} =
        if tau i = i then 2 else 1 := by
  classical
  let A := {c : fixed sigma.toMonoidHom 1 // c = 1 ∨ (c = minus sigma hminus ∧ tau i = i)}
  have hiff := self_twist_iff iota sigma F s M character tau htau hJ hminus lineEquiv
    norm hnorm hclass nw hnw hswap hconjugation hcentral i
  let E : A ≃ {ell : H ⧸ M →* ℂˣ //
      (character s i).twist (ell.comp (QuotientGroup.mk' M)) = character s i} := {
    toFun := fun c => ⟨lineEquiv c.val, (hiff c.val).mpr c.property⟩
    invFun := fun ell => ⟨lineEquiv.symm ell.val, (hiff _).mp (by
      simpa only [lineEquiv.apply_symm_apply] using ell.property)⟩
    left_inv := fun c => Subtype.ext (lineEquiv.symm_apply_apply c.val)
    right_inv := fun ell => Subtype.ext (lineEquiv.apply_symm_apply ell.val) }
  rw [← Nat.card_congr E]
  by_cases hi : tau i = i
  · rw [if_pos hi]
    apply Nat.card_eq_two_iff.mpr
    refine ⟨⟨1, Or.inl rfl⟩, ⟨minus sigma hminus, Or.inr ⟨rfl, hi⟩⟩, ?_, ?_⟩
    · intro he
      exact hodd (congrArg (fun a : A => (a.val.val : K)) he).symm
    · ext c
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      rcases c.property with hc | ⟨hc, _⟩
      · exact Or.inl (Subtype.ext hc)
      · exact Or.inr (Subtype.ext hc)
  · rw [if_neg hi]
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨1, Or.inl rfl⟩, ?_⟩
    intro c
    rcases c.property with hc | ⟨_, hc⟩
    · exact Subtype.ext hc
    · exact (hi hc).elim

include htau hJ hnorm hclass hnw hswap hconjugation hcentral in
theorem original_constituents_card [IsCyclic (H ⧸ M)] (i : I) (hodd : (-1 : K) ≠ 1) :
    Nat.card {rho : Irr M // Irr.LiesAbove M.subtype rho (character s i)} =
      if tau i = i then 2 else 1 := by
  rw [CyclicRestrictionCountsR4.constituents_card_eq_selftwists_card]
  exact self_twists_card iota sigma F s M character tau htau hJ hminus lineEquiv
    norm hnorm hclass nw hnw hswap hconjugation hcentral i hodd

include htau hJ hnorm hclass hnw hswap hconjugation hcentral in
theorem original_packets_eq_iff [IsCyclic (H ⧸ M)] (i j : I) :
    {rho : Irr M | Irr.LiesAbove M.subtype rho (character s i)} =
      {rho : Irr M | Irr.LiesAbove M.subtype rho (character s j)} ↔
        j = i ∨ j = tau i := by
  rw [CyclicRestrictionPacketsR5.packets_eq_iff_quotient_twist]
  constructor
  · rintro ⟨ell, he⟩
    exact quotient_twist_orbit iota sigma F s M character tau htau hJ hminus lineEquiv
      norm hnorm hclass nw hnw hswap hconjugation hcentral i j ell he
  · rintro (rfl | rfl)
    · refine ⟨1, ?_⟩
      apply Irr.ext
      intro h
      simp only [Irr.twist_apply, MonoidHom.comp_apply, MonoidHom.one_apply, Units.val_one, one_mul]
    · exact ⟨lineEquiv (minus sigma hminus),
        (minus_twist iota sigma F s M character tau htau hminus lineEquiv
          nw hnw hswap hconjugation hcentral i).symm⟩

end Feit.E7D4OriginalComponentTwistsR45
