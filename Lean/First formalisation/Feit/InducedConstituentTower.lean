import Feit.LadischConstituents

/-!
# Constituents below an induced homogeneous restriction

For actual nested subgroups `K ≤ L ≤ G`, Frobenius reciprocity transports
occurrence of an irreducible `tau = Ind_K^L nu` into occurrence of `nu` on
the original subgroup `K`. Positive homogeneous restriction therefore proves
the occurrence hypothesis used in the BKNT branch of `red:primitive`.
No normality, constituent membership, or Clifford theorem is assumed here.
-/

noncomputable section

namespace Feit

variable {G : Type*} [Group G] [Finite G]
  (K L : Subgroup G) (hKL : K ≤ L)
  (ν : OrdinaryIrreducibleCharacter K) (τ : OrdinaryIrreducibleCharacter L)

/-- Actual constituent reciprocity through two literal nested subgroups.
The inducing representation is transported by the explicit subgroup equivalence. -/
theorem nonzeroHom_induced_subgroup_iff
    (hτ : τ.character = inducedCharacterFunction (K.subgroupOf L)
      (fun k => ν.character (Subgroup.subgroupOfEquivOfLe hKL k)))
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ G W) :
    (∃ f : Representation.IntertwiningMap ν.representation (σ.comp K.subtype), f ≠ 0) ↔
      (∃ f : Representation.IntertwiningMap τ.representation (σ.comp L.subtype), f ≠ 0) := by
  let : Fintype L := Fintype.ofFinite L
  let e := Subgroup.subgroupOfEquivOfLe hKL
  exact (nonzero_intertwiner_comp_iff_of_surjective ν.representation
    (σ.comp K.subtype) e.toMonoidHom e.surjective).symm.trans
    (nonzeroHom_induced_iff (K.subgroupOf L) (ν.pullbackOfEquiv e) τ hτ
      (σ.comp L.subtype))

/-- A positive homogeneous restriction supplies a nonzero map from its
actual inducing character on `K`. The ambient representation may be reducible. -/
theorem nonzeroHom_induced_of_homogeneous_restriction
    (hτ : τ.character = inducedCharacterFunction (K.subgroupOf L)
      (fun k => ν.character (Subgroup.subgroupOfEquivOfLe hKL k)))
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ G W) (m : ℕ) (hm : 0 < m)
    (hσ : ∀ l : L, σ.character (l : G) = (m : ℂ) * τ.character l) :
    ∃ f : Representation.IntertwiningMap ν.representation (σ.comp K.subtype), f ≠ 0 := by
  apply (nonzeroHom_induced_subgroup_iff K L hKL ν τ hτ σ).mpr
  let : Representation.IsIrreducible τ.representation := τ.irreducible
  apply (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp
  rw [finrank_intertwining_of_character_multiple τ.representation
    (σ.comp L.subtype) m (funext hσ)]
  exact hm

/-- The same occurrence equivalence for actual irreducible trace functions. -/
theorem liesAbove_induced_subgroup_iff
    (hτ : τ.character = inducedCharacterFunction (K.subgroupOf L)
      (fun k => ν.character (Subgroup.subgroupOfEquivOfLe hKL k)))
    (χ : Irr G) :
    Irr.LiesAbove K.subtype (Irr.ofOrdinary ν) χ ↔
      Irr.LiesAbove L.subtype (Irr.ofOrdinary τ) χ := by
  rw [Irr.liesAbove_iff_nonzero_intertwiner_of_realizations
    K.subtype (Irr.ofOrdinary ν) χ ν.representation χ.realization.representation
      rfl χ.realization_character,
    Irr.liesAbove_iff_nonzero_intertwiner_of_realizations
    L.subtype (Irr.ofOrdinary τ) χ τ.representation χ.realization.representation
      rfl χ.realization_character]
  exact nonzeroHom_induced_subgroup_iff K L hKL ν τ hτ χ.realization.representation

/-- The BKNT occurrence hypothesis follows from the literal positive
restriction and induction identities, with `nu` on the original `K`. -/
theorem liesAbove_of_induced_homogeneous_restriction
    (hτ : τ.character = inducedCharacterFunction (K.subgroupOf L)
      (fun k => ν.character (Subgroup.subgroupOfEquivOfLe hKL k)))
    (χ : Irr G) (m : ℕ) (hm : 0 < m)
    (hχ : ∀ l : L, χ (l : G) = (m : ℂ) * τ.character l) :
    Irr.LiesAbove K.subtype (Irr.ofOrdinary ν) χ := by
  apply (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations
    K.subtype (Irr.ofOrdinary ν) χ ν.representation χ.realization.representation
      rfl χ.realization_character).mpr
  apply nonzeroHom_induced_of_homogeneous_restriction K L hKL ν τ hτ
    χ.realization.representation m hm
  intro l
  change χ.realization.character (l : G) = _
  rw [χ.realization_character]
  exact hχ l

end Feit
