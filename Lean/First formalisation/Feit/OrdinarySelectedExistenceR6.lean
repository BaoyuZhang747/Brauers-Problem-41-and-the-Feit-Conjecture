import Feit.OrdinarySelectedPacketR6

/-! A literal total eta restriction multiplicity of one constructs the
unique actual constituent selected by eta. Both constituent multiplicities
are proved to equal one using the actual nonnegative ordinary expansion.
The source-family total multiplicity remains a separate manuscript proof
obligation; neither a chosen constituent nor selection existence is assumed. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.OrdinarySelectedExistenceR6
open OrdinarySelectedPacketR6

variable {G N U : Type} [Group G] [Group N] [Group U]
  [Finite G] [Finite N] [Finite U]
  (i : N →* G) (j : U →* N) (rho : Irr G) (eta : Irr U)
  (htotal : characterInnerProduct (eta : U → ℂ) ((rho : G → ℂ) ∘ i ∘ j) = 1)

include htotal in
theorem exists_pairings_one : ∃ chi : Irr N,
    characterInnerProduct (chi : N → ℂ) ((rho : G → ℂ) ∘ i) = 1 ∧
      characterInnerProduct (eta : U → ℂ) ((chi : N → ℂ) ∘ j) = 1 := by
  let v := OrdinaryVirtualExpansionR2.character (rho.realization.representation.comp i)
  let m (xi : Irr N) : ℤ := Module.finrank ℂ (Representation.IntertwiningMap
    eta.realization.representation (xi.realization.representation.comp j))
  have hv (xi : Irr N) : 0 ≤ v xi := OrdinaryVirtualExpansionR2.coefficient_nonnegative _ xi
  have hm (xi : Irr N) : 0 ≤ m xi := Int.natCast_nonneg _
  have hs := total_multiplicity_sum i j rho eta htotal
  change ∑ xi ∈ v.support, v xi * m xi = 1 at hs
  obtain ⟨chi, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ xi ∈ v.support, v xi * m xi) ≠ 0 by rw [hs]; exact one_ne_zero)
  have hbound : v chi * m chi ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun xi _ => mul_nonneg (hv xi) (hm xi)) hc
  have hvpos : 1 ≤ v chi := by
    have hnv := (mul_ne_zero_iff.mp hne).1
    have hvc := hv chi
    omega
  have hmpos : 1 ≤ m chi := by
    have hnm := (mul_ne_zero_iff.mp hne).2
    have hmc := hm chi
    omega
  have hvone : v chi = 1 := by nlinarith
  have hmone : m chi = 1 := by nlinarith
  refine ⟨chi, ?_, ?_⟩
  · have hp := OrdinaryVirtualExpansionR2.coefficient_pairing
      (rho.realization.representation.comp i) chi
    change (v chi : ℂ) = characterInnerProduct (chi : N → ℂ)
      (rho.realization.character ∘ i) at hp
    rw [hvone, Int.cast_one, Irr.realization_character] at hp
    exact hp.symm
  · rw [Irr.pairing_eq_finrank]
    have hn : Module.finrank ℂ (Representation.IntertwiningMap
        eta.realization.representation (chi.realization.representation.comp j)) = 1 := by
      dsimp [m] at hmone
      exact_mod_cast hmone
    rw [hn, Nat.cast_one]

include htotal in
theorem exists_unique_selected : ∃! chi : Irr N,
    Irr.LiesAbove i chi rho ∧ Irr.LiesAbove j eta chi := by
  obtain ⟨chi, hi, hj⟩ := exists_pairings_one i j rho eta htotal
  have hi' : Irr.LiesAbove i chi rho := by change _ ≠ 0; rw [hi]; exact one_ne_zero
  have hj' : Irr.LiesAbove j eta chi := by change _ ≠ 0; rw [hj]; exact one_ne_zero
  exact ⟨chi, ⟨hi', hj'⟩, fun psi hp =>
    selected_unique i j rho eta htotal chi psi hi' hj' hp.1 hp.2⟩

include htotal in
theorem pairings_one_of_selected (chi : Irr N)
    (hi : Irr.LiesAbove i chi rho) (hj : Irr.LiesAbove j eta chi) :
    characterInnerProduct (chi : N → ℂ) ((rho : G → ℂ) ∘ i) = 1 ∧
      characterInnerProduct (eta : U → ℂ) ((chi : N → ℂ) ∘ j) = 1 := by
  obtain ⟨psi, hp, hq⟩ := exists_pairings_one i j rho eta htotal
  have hp' : Irr.LiesAbove i psi rho := by change _ ≠ 0; rw [hp]; exact one_ne_zero
  have hq' : Irr.LiesAbove j eta psi := by change _ ≠ 0; rw [hq]; exact one_ne_zero
  have he := selected_unique i j rho eta htotal chi psi hi hj hp' hq'
  exact he ▸ ⟨hp, hq⟩

end Feit.OrdinarySelectedExistenceR6
