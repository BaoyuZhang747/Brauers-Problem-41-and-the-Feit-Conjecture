import Feit.CyclicRestrictionCountsR4

/-! The actual A7 diagonal pair, recovered from the original regular
restriction. The proved two-constituent count and the actual inner/diagonal
action on the derived subgroup force diagonal noninvariance. Multiplicity
one and the existing integral trace expansion recover the literal pair sum.
No distinctness, second constituent or restricted-character equality is
assumed. The count is to be supplied by the original selftwist theorem. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7A7OriginalPairRestrictionR44

variable {H : Type} [Group H] [Finite H]
  (M : Subgroup H) [M.Normal] [IsCyclic (H ⧸ M)]
  (delta : MulAut M)
  (hform : ∀ g : H, ∃ n : M,
    MulAut.conjNormal g = MulAut.conj n ∨
      MulAut.conjNormal g = MulAut.conj n * delta)
  (Theta : Irr H) (rho : Irr M) (hrho : Irr.LiesAbove M.subtype rho Theta)

include hform hrho in
theorem constituent_mem_pair (tau : Irr M) (htau : Irr.LiesAbove M.subtype tau Theta) :
    tau = rho ∨ tau = Irr.automorphism delta.symm rho := by
  obtain ⟨g, hg⟩ := OrdinaryCliffordOrbitR3.constituents_conjugate M Theta rho tau hrho htau
  obtain ⟨n, hn | hn⟩ := hform g⁻¹
  · left
    rw [← hg]
    apply Irr.ext
    intro x
    rw [Irr.automorphism_apply]
    have hi : (MulAut.conjNormal g).symm = MulAut.conjNormal g⁻¹ :=
      (map_inv (MulAut.conjNormal : H →* MulAut M) g).symm
    rw [hi, hn]
    exact rho.apply_conj x n
  · right
    rw [← hg]
    apply Irr.ext
    intro x
    rw [Irr.automorphism_apply, Irr.automorphism_apply]
    have hi : (MulAut.conjNormal g).symm = MulAut.conjNormal g⁻¹ :=
      (map_inv (MulAut.conjNormal : H →* MulAut M) g).symm
    rw [hi, hn]
    change rho (n * delta x * n⁻¹) = rho (delta x)
    exact rho.apply_conj (delta x) n

include hform hrho in
theorem actual_pair
    (hcard : Nat.card {tau : Irr M // Irr.LiesAbove M.subtype tau Theta} = 2) :
    rho ≠ Irr.automorphism delta.symm rho ∧
      Irr.LiesAbove M.subtype (Irr.automorphism delta.symm rho) Theta ∧
      ∀ tau : Irr M, Irr.LiesAbove M.subtype tau Theta ↔
        tau = rho ∨ tau = Irr.automorphism delta.symm rho := by
  obtain ⟨tau, hne, _⟩ := (Nat.card_eq_two_iff'
    (⟨rho, hrho⟩ : {tau : Irr M // Irr.LiesAbove M.subtype tau Theta})).mp hcard
  have ht : tau.val = Irr.automorphism delta.symm rho := by
    rcases constituent_mem_pair M delta hform Theta rho hrho tau.val tau.property with h | h
    · exact False.elim (hne (Subtype.ext h))
    · exact h
  have hneq : rho ≠ Irr.automorphism delta.symm rho := by
    intro he
    exact hne (Subtype.ext (ht.trans he.symm))
  have hpsi : Irr.LiesAbove M.subtype (Irr.automorphism delta.symm rho) Theta := ht ▸ tau.property
  refine ⟨hneq, hpsi, ?_⟩
  intro chi
  constructor
  · exact constituent_mem_pair M delta hform Theta rho hrho chi
  · rintro (rfl | rfl)
    · exact hrho
    · exact hpsi

include hform hrho in
/-- The original restriction is literally the sum of the two diagonal
constituents; the scalar products are computed by retained cyclic Clifford
theory on the actual normal subgroup. -/
theorem literal_pair_sum
    (hcard : Nat.card {tau : Irr M // Irr.LiesAbove M.subtype tau Theta} = 2) :
    rho ≠ Irr.automorphism delta.symm rho ∧
      ∀ n : M, Theta (n : H) = rho n + rho (delta n) := by
  classical
  obtain ⟨hne, hpsi, hpacket⟩ := actual_pair M delta hform Theta rho hrho hcard
  let psi := Irr.automorphism delta.symm rho
  let R := Theta.realization.representation.comp M.subtype
  let v := OrdinaryVirtualExpansionR2.character R
  have hv : v = Finsupp.single rho 1 + Finsupp.single psi 1 := by
    apply Finsupp.ext
    intro tau
    have hc := OrdinaryVirtualExpansionR2.coefficient_pairing R tau
    change (v tau : ℂ) = characterInnerProduct (tau : M → ℂ)
      (Theta.realization.character ∘ M.subtype) at hc
    rw [Irr.realization_character] at hc
    have he : (v tau : ℂ) = ((Finsupp.single rho 1 + Finsupp.single psi 1 :
        VirtualCharacter M) tau : ℂ) := by
      rw [hc]
      by_cases ht : tau = rho
      · subst tau
        rw [CyclicOrdinaryRestrictionR3.pairing_eq_one M Theta rho hrho]
        simp [Finsupp.single_apply, psi, hne, Ne.symm hne]
      · by_cases hs : tau = psi
        · subst tau
          rw [CyclicOrdinaryRestrictionR3.pairing_eq_one M Theta psi hpsi]
          simp [Finsupp.single_apply, ht, Ne.symm ht]
        · have hn : ¬ Irr.LiesAbove M.subtype tau Theta := by
            intro ha
            exact ((hpacket tau).mp ha).elim ht hs
          rw [not_ne_iff.mp hn]
          simp [Finsupp.single_apply, ht, hs, Ne.symm ht, Ne.symm hs]
    exact_mod_cast he
  refine ⟨hne, ?_⟩
  intro n
  have he := congrFun (OrdinaryVirtualExpansionR2.character_values R) n
  change VirtualCharacter.character v n = Theta.realization.character (n : H) at he
  rw [hv, Irr.realization_character] at he
  simpa only [VirtualCharacter.character_add, VirtualCharacter.character_single,
    Pi.add_apply, Int.cast_one, one_mul, psi, Irr.automorphism_apply,
    MulEquiv.symm_symm] using he.symm

end Feit.E7A7OriginalPairRestrictionR44
