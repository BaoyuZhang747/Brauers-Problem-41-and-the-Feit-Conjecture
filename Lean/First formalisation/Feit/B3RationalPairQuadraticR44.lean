import Feit.VirtualSelectedIrrR2
import Feit.ExtensionGaloisOrbitDegree

/-! The original rational-pair deduction in the paired odd-B/B3 argument.
The literal sum of two distinct irreducible trace functions is rational.
Its signed multiplicities therefore confine each actual Galois orbit to
these two characters, and the retained field-fixer theorem gives degree
at most two. No quadraticity or orbit-size premise is supplied.
The actual rationality of the manuscript's diagonal pair still needs its
same-series Jordan/source derivation; this lemma does not assert that input. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3RationalPairQuadraticR44

variable {G : Type*} [Group G] [Finite G]

theorem conjugate_mem_pair (h : BrauerRealisationInput G)
    (chi psi : Irr G) (hne : chi ≠ psi)
    (hsum : ∀ g, ∃ r : ℚ, chi g + psi g = (r : ℂ))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    Irr.galoisConjugate h sigma chi = chi ∨
      Irr.galoisConjugate h sigma chi = psi := by
  classical
  let v : VirtualCharacter G := Finsupp.single chi 1 + Finsupp.single psi 1
  have hv : VirtualCharacter.RationalValuesR2 v := by
    intro g
    obtain ⟨r, hr⟩ := hsum g
    exact ⟨r, by simpa [v, VirtualCharacter.character_add,
      VirtualCharacter.character_single] using hr⟩
  have hc := VirtualCharacter.coefficient_conjugate_of_rational_r2 h sigma v hv chi
  by_contra hn
  push_neg at hn
  have hz : (0 : ℤ) = 1 := by
    simpa [v, Finsupp.single_apply, hn.1, hn.2, hne, Ne.symm hne] using hc
  omega

/-- The actual character field of either member of a rational distinct pair
is at most quadratic, by the existing field/Galois correspondence. -/
theorem finrank_le_two (h : BrauerRealisationInput G)
    (chi psi : Irr G) (hne : chi ≠ psi)
    (hsum : ∀ g, ∃ r : ℚ, chi g + psi g = (r : ℂ)) :
    Module.finrank ℚ chi.field ≤ 2 := by
  classical
  let hbot : (⊥ : IntermediateField ℚ ℂ) ≤ cyclotomicClosure := bot_le
  let Gamma := (IntermediateField.restrict hbot).fixingSubgroup
  letI : MulAction Gamma (Irr G) := {
    smul sigma x := Irr.galoisConjugate h sigma.val x
    one_smul x := Irr.galoisConjugate_one h x
    mul_smul sigma tau x := Irr.galoisConjugate_mul h sigma.val tau.val x }
  have hfix : MulAction.stabilizer Gamma chi =
      (ExtensionReturnFieldDegree.characterFieldInClosure chi).fixingSubgroup.subgroupOf
        Gamma := by
    ext sigma
    change Irr.galoisConjugate h sigma.val chi = chi ↔
      sigma.val ∈ (ExtensionReturnFieldDegree.characterFieldInClosure chi).fixingSubgroup
    rw [Irr.galoisConjugate_eq_self_iff,
      ExtensionReturnFieldDegree.mem_characterFieldInClosure_fixing]
  have hm (z : MulAction.orbit Gamma chi) : z.val = chi ∨ z.val = psi := by
    obtain ⟨sigma, hsigma⟩ := z.property
    have hh := conjugate_mem_pair h chi psi hne hsum sigma.val
    change Irr.galoisConjugate h sigma.val chi = z.val at hsigma
    simpa only [hsigma] using hh
  let code : MulAction.orbit Gamma chi → Fin 2 :=
    fun z => if z.val = chi then 0 else 1
  have hinj : Function.Injective code := by
    intro x y he
    by_cases hx : x.val = chi
    · by_cases hy : y.val = chi
      · exact Subtype.ext (hx.trans hy.symm)
      · simp [code, hx, hy] at he
    · by_cases hy : y.val = chi
      · simp [code, hx, hy] at he
      · exact Subtype.ext (((hm x).resolve_left hx).trans
          ((hm y).resolve_left hy).symm)
  have hcard : Nat.card (MulAction.orbit Gamma chi) ≤ 2 := by
    simpa using Nat.card_le_card_of_injective code hinj
  have hdegree : Module.finrank ℚ chi.field =
      Nat.card (MulAction.orbit Gamma chi) := by
    calc
      Module.finrank ℚ chi.field =
          ((ExtensionReturnFieldDegree.characterFieldInClosure chi).fixingSubgroup.subgroupOf
            Gamma).index := by
        simpa only [bot_sup_eq, IntermediateField.relfinrank_bot_left] using
          ExtensionReturnFieldDegree.relative_degree_eq_character_fixing_index chi ⊥ hbot
      _ = (MulAction.stabilizer Gamma chi).index := congrArg Subgroup.index hfix.symm
      _ = Nat.card (MulAction.orbit Gamma chi) :=
        (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer Gamma chi)).symm
  exact hdegree.trans_le hcard

end Feit.B3RationalPairQuadraticR44
