import Feit.OrdinaryVirtualExpansionR2

/-! A literal total restriction multiplicity of one determines the unique
constituent selected by a fixed irreducible subgroup character. The proof
uses the nonnegative multiplicities of the actual ordinary representation.
For the staircase manuscript the total multiplicity-one premise remains an
open source obligation; no selection, uniqueness or field assertion is an
input, and this auxiliary does not assert that premise for any source label. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.OrdinarySelectedPacketR6

variable {G N U : Type} [Group G] [Group N] [Group U]
  [Finite G] [Finite N] [Finite U]

omit [Finite N] in
theorem pairing_virtual_sum (j : U →* N) (eta : Irr U) (v : VirtualCharacter N) :
    characterInnerProduct (eta : U → ℂ) (VirtualCharacter.character v ∘ j) =
      v.sum (fun chi z => (z : ℂ) *
        characterInnerProduct (eta : U → ℂ) ((chi : N → ℂ) ∘ j)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [characterInnerProduct]
  | add v w hv hw =>
    have hadd : characterInnerProduct (eta : U → ℂ)
        (VirtualCharacter.character (v + w) ∘ j) =
        characterInnerProduct (eta : U → ℂ) (VirtualCharacter.character v ∘ j) +
          characterInnerProduct (eta : U → ℂ) (VirtualCharacter.character w ∘ j) := by
      simp [VirtualCharacter.character_add, characterInnerProduct,
        add_mul, Finset.sum_add_distrib, mul_add]
    rw [hadd, hv, hw, Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])]
  | single chi z =>
    simp only [VirtualCharacter.character_single]
    rw [Finsupp.sum_single_index (by simp)]
    unfold characterInnerProduct
    simp only [Function.comp_apply, mul_assoc, ← Finset.mul_sum]
    ring

/-- The finite sum is made from actual intertwiner dimensions. -/
theorem total_multiplicity_sum (i : N →* G) (j : U →* N) (rho : Irr G)
    (eta : Irr U)
    (htotal : characterInnerProduct (eta : U → ℂ) ((rho : G → ℂ) ∘ i ∘ j) = 1) :
    (OrdinaryVirtualExpansionR2.character (rho.realization.representation.comp i)).sum
      (fun chi z => z * (Module.finrank ℂ (Representation.IntertwiningMap
        eta.realization.representation (chi.realization.representation.comp j)) : ℤ)) = 1 := by
  let v := OrdinaryVirtualExpansionR2.character (rho.realization.representation.comp i)
  have hv : VirtualCharacter.character v = (rho : G → ℂ) ∘ i := by
    rw [OrdinaryVirtualExpansionR2.character_values]
    change rho.realization.character ∘ i = _
    rw [Irr.realization_character]
  have hs := pairing_virtual_sum j eta v
  have htotal' : characterInnerProduct (eta : U → ℂ) (((rho : G → ℂ) ∘ i) ∘ j) = 1 :=
    htotal
  rw [hv, htotal'] at hs
  simp_rw [Irr.pairing_eq_finrank] at hs
  change (∑ chi ∈ v.support, v chi * (Module.finrank ℂ
    (Representation.IntertwiningMap eta.realization.representation
      (chi.realization.representation.comp j)) : ℤ)) = 1
  exact_mod_cast hs.symm

/-- Two constituents selected by eta must coincide when the total actual
eta multiplicity in the ambient restriction is one. -/
theorem selected_unique (i : N →* G) (j : U →* N) (rho : Irr G) (eta : Irr U)
    (htotal : characterInnerProduct (eta : U → ℂ) ((rho : G → ℂ) ∘ i ∘ j) = 1)
    (chi psi : Irr N) (hchi : Irr.LiesAbove i chi rho) (heta : Irr.LiesAbove j eta chi)
    (hpsi : Irr.LiesAbove i psi rho) (hetapsi : Irr.LiesAbove j eta psi) : psi = chi := by
  let v := OrdinaryVirtualExpansionR2.character (rho.realization.representation.comp i)
  let m (xi : Irr N) : ℤ := Module.finrank ℂ (Representation.IntertwiningMap
    eta.realization.representation (xi.realization.representation.comp j))
  have hv (xi : Irr N) : 0 ≤ v xi := OrdinaryVirtualExpansionR2.coefficient_nonnegative _ xi
  have hm (xi : Irr N) : 0 ≤ m xi := Int.natCast_nonneg _
  have hpos (xi : Irr N) (hi : Irr.LiesAbove i xi rho) (hj : Irr.LiesAbove j eta xi) :
      xi ∈ v.support ∧ 1 ≤ v xi * m xi := by
    have hvi : v xi ≠ 0 := by
      intro he
      have hp := OrdinaryVirtualExpansionR2.coefficient_pairing
        (rho.realization.representation.comp i) xi
      change (v xi : ℂ) = characterInnerProduct (xi : N → ℂ)
        (rho.realization.character ∘ i) at hp
      rw [Irr.realization_character, he, Int.cast_zero] at hp
      exact hi hp.symm
    have hmi : m xi ≠ 0 := by
      intro he
      apply hj
      rw [Irr.pairing_eq_finrank]
      have hz : Module.finrank ℂ (Representation.IntertwiningMap
          eta.realization.representation (xi.realization.representation.comp j)) = 0 :=
        Int.natCast_eq_zero.mp he
      rw [hz, Nat.cast_zero]
    exact ⟨Finsupp.mem_support_iff.mpr hvi, by
      have hvi0 := hv xi
      have hmi0 := hm xi
      have ha : 1 ≤ v xi := by omega
      have hb : 1 ≤ m xi := by omega
      nlinarith⟩
  have hc := hpos chi hchi heta
  have hp := hpos psi hpsi hetapsi
  by_contra hne
  have hsub : ({chi, psi} : Finset (Irr N)) ⊆ v.support := by
    intro xi hxi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxi
    rcases hxi with rfl | rfl
    · exact hc.1
    · exact hp.1
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun xi _ _ => mul_nonneg (hv xi) (hm xi))
  have ht := total_multiplicity_sum i j rho eta htotal
  change ∑ xi ∈ v.support, v xi * m xi = 1 at ht
  have hpair : ∑ xi ∈ ({chi, psi} : Finset (Irr N)), v xi * m xi =
      v chi * m chi + v psi * m psi := by
    simp [Ne.symm hne]
  rw [hpair, ht] at hsum
  omega

end Feit.OrdinarySelectedPacketR6
