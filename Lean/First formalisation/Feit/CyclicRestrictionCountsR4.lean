import Feit.CyclicSelfTwistCardinalityR3
import Feit.OrdinaryCliffordOrbitR3
import Feit.CyclicOrdinaryRestrictionR3
import Feit.OrdinaryVirtualExpansionR2

/-!
# Restriction constituents and quotient-linear selftwists

The two independently proved counts have the same actual constituent inertia
subgroup.  Their equality therefore counts the literal restriction packet.
Existence of a constituent is derived from the genuine integral character of
the restriction; it is not a hypothesis of the final count.
-/

noncomputable section
namespace Feit.CyclicRestrictionCountsR4

variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H]

/-- Every restriction of an actual ordinary irreducible has an actual
irreducible constituent, even without normality or injectivity. -/
theorem exists_constituent (j : H →* G) (χ : Irr G) :
    ∃ θ : Irr H, Irr.LiesAbove j θ χ := by
  classical
  let R : Representation ℂ H (Fin χ.realization.dimension → ℂ) :=
    χ.realization.representation.comp j
  let v := OrdinaryVirtualExpansionR2.character R
  by_contra h
  push Not at h
  have hv : v = 0 := by
    apply Finsupp.ext
    intro θ
    have hz : characterInnerProduct (θ : H → ℂ) R.character = 0 := by
      have hr : R.character = (χ : G → ℂ) ∘ j := by
        funext x
        exact congrFun χ.realization_character (j x)
      rw [hr]
      exact not_ne_iff.mp (h θ)
    have he := OrdinaryVirtualExpansionR2.coefficient_pairing R θ
    rw [hz] at he
    exact_mod_cast he
  have he := congrFun (OrdinaryVirtualExpansionR2.character_values R) 1
  change VirtualCharacter.character v 1 = R.character 1 at he
  rw [hv, VirtualCharacter.character_zero] at he
  have hr : R.character 1 = χ 1 := by
    change χ.realization.character (j 1) = χ 1
    rw [map_one, χ.realization_character]
  rw [hr, Irr.apply_one] at he
  exact (Nat.cast_ne_zero.mpr χ.degree_pos.ne' : (χ.degree : ℂ) ≠ 0) he.symm

variable (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]

/-- The actual distinct constituents and actual quotient-linear selftwists
are counted by the same inertia index. -/
theorem constituents_card_eq_selftwists_card (χ : Irr G) :
    Nat.card {θ : Irr N // Irr.LiesAbove N.subtype θ χ} =
      Nat.card {ℓ : G ⧸ N →* ℂˣ //
        χ.twist (ℓ.comp (QuotientGroup.mk' N)) = χ} := by
  obtain ⟨θ, hθ⟩ := exists_constituent N.subtype χ
  exact (OrdinaryCliffordOrbitR3.constituents_card N χ θ hθ).trans
    (CyclicSelfTwistCardinalityR3.selftwists_card N χ θ hθ).symm

/-- In the same actual restriction, every coefficient is zero or one. -/
theorem pairing_zero_or_one (χ : Irr G) (θ : Irr N) :
    characterInnerProduct (θ : N → ℂ) ((χ : G → ℂ) ∘ N.subtype) = 0 ∨
    characterInnerProduct (θ : N → ℂ) ((χ : G → ℂ) ∘ N.subtype) = 1 :=
  CyclicOrdinaryRestrictionR3.pairing_zero_or_one N χ θ

end Feit.CyclicRestrictionCountsR4
