import Feit.LadischReplacementInput
import Feit.InductionConstituents

/-!
# The prescribed normal constituent in a Ladisch replacement

The literal equality `eta = Ind_C^Z nu` in the published replacement data
implies an equivalence of constituent conditions for every representation
restricted through `Z`. Frobenius reciprocity proves both directions; in
particular a common `nu` constituent gives the same prescribed `eta`, with
no additional Clifford correspondence or uniqueness premise.
-/

noncomputable section

namespace Feit

section ActingGroup

variable {K H G V W : Type*} [Field K] [Monoid H] [Monoid G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Simultaneous pullback along a surjective acting-group map preserves and
reflects existence of an actual nonzero intertwiner. -/
theorem nonzero_intertwiner_comp_iff_of_surjective
    (ρ : Representation K G V) (σ : Representation K G W)
    (j : H →* G) (hj : Function.Surjective j) :
    (∃ f : Representation.IntertwiningMap (ρ.comp j) (σ.comp j), f ≠ 0) ↔
      (∃ f : Representation.IntertwiningMap ρ σ, f ≠ 0) := by
  constructor
  · rintro ⟨f, hf⟩
    let g : Representation.IntertwiningMap ρ σ :=
      { toLinearMap := f.toLinearMap
        isIntertwining' x := by
          obtain ⟨y, rfl⟩ := hj x
          exact f.isIntertwining' y }
    refine ⟨g, ?_⟩
    intro hg
    apply hf
    ext v
    exact congrArg (fun a : Representation.IntertwiningMap ρ σ => a v) hg
  · rintro ⟨f, hf⟩
    let g : Representation.IntertwiningMap (ρ.comp j) (σ.comp j) :=
      { toLinearMap := f.toLinearMap
        isIntertwining' x := f.isIntertwining' (j x) }
    refine ⟨g, ?_⟩
    intro hg
    apply hf
    ext v
    exact congrArg
      (fun a : Representation.IntertwiningMap (ρ.comp j) (σ.comp j) => a v) hg

end ActingGroup

namespace LadischReplacement.Data

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
  {Z₀ : Subgroup G} [Z₀.Normal] {η₀ : OrdinaryIrreducibleCharacter Z₀}
  {Z : Subgroup A} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}
  (D : LadischReplacement.Data Z₀ η₀ Z η)

/-- The actual inducing character on `C` viewed as a subgroup of `Z`. -/
def nuInZ : OrdinaryIrreducibleCharacter (D.C.subgroupOf Z) :=
  D.nu.pullbackOfEquiv (Subgroup.subgroupOfEquivOfLe D.C_le_Z)

theorem eta_induced_nuInZ :
    η.character = inducedCharacterFunction (D.C.subgroupOf Z) D.nuInZ.character :=
  D.eta_induced

/-- Frobenius reciprocity for the prescribed replacement characters, after
restriction through any acting-group map out of `Z`. The target representation
need not be irreducible. -/
theorem nonzeroHom_nu_iff_eta
    {T W : Type*} [Group T] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (j : Z →* T) (σ : Representation ℂ T W) :
    (∃ f : Representation.IntertwiningMap D.nu.representation
      (σ.comp (j.comp (Subgroup.inclusion D.C_le_Z))), f ≠ 0) ↔
    (∃ f : Representation.IntertwiningMap η.representation (σ.comp j), f ≠ 0) := by
  let : Fintype Z := Fintype.ofFinite Z
  exact (nonzero_intertwiner_comp_iff_of_surjective D.nu.representation
    (σ.comp (j.comp (Subgroup.inclusion D.C_le_Z)))
    (Subgroup.subgroupOfEquivOfLe D.C_le_Z).toMonoidHom
    (Subgroup.subgroupOfEquivOfLe D.C_le_Z).surjective).symm.trans
    (nonzeroHom_induced_iff (D.C.subgroupOf Z) D.nuInZ η
      D.eta_induced_nuInZ (σ.comp j))

/-- A trace character lies above `nu` precisely when it lies above the same
prescribed `eta`. This statement is independent of its chosen realization. -/
theorem liesAbove_nu_iff_eta {T : Type*} [Group T]
    (j : Z →* T) (χ : Irr T) :
    Irr.LiesAbove (j.comp (Subgroup.inclusion D.C_le_Z)) (Irr.ofOrdinary D.nu) χ ↔
      Irr.LiesAbove j (Irr.ofOrdinary η) χ := by
  rw [Irr.liesAbove_iff_nonzero_intertwiner_of_realizations
    (j.comp (Subgroup.inclusion D.C_le_Z)) (Irr.ofOrdinary D.nu) χ
    D.nu.representation χ.realization.representation rfl χ.realization_character,
    Irr.liesAbove_iff_nonzero_intertwiner_of_realizations
    j (Irr.ofOrdinary η) χ η.representation χ.realization.representation
      rfl χ.realization_character]
  exact D.nonzeroHom_nu_iff_eta j χ.realization.representation

/-- The prescribed inducing character is an actual constituent of `eta`. -/
theorem nu_liesAbove_eta :
    Irr.LiesAbove (Subgroup.inclusion D.C_le_Z) (Irr.ofOrdinary D.nu)
      (Irr.ofOrdinary η) := by
  apply (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations
    (Subgroup.inclusion D.C_le_Z) (Irr.ofOrdinary D.nu) (Irr.ofOrdinary η)
    D.nu.representation η.representation rfl rfl).mpr
  apply (D.nonzeroHom_nu_iff_eta (MonoidHom.id Z) η.representation).mpr
  let : Representation.IsIrreducible η.representation := η.irreducible
  exact exists_nonzero_intertwining_of_character_eq η.representation η.representation rfl

/-- The equivalence along literal inclusions in any intermediate group
containing `Z`; the reverse direction supplies the required same-`eta` clause. -/
theorem liesAbove_nu_iff_eta_in_subgroup (H : Subgroup A) (hZH : Z ≤ H)
    (χ : Irr H) :
    Irr.LiesAbove (Subgroup.inclusion (D.C_le_Z.trans hZH)) (Irr.ofOrdinary D.nu) χ ↔
      Irr.LiesAbove (Subgroup.inclusion hZH) (Irr.ofOrdinary η) χ :=
  D.liesAbove_nu_iff_eta (Subgroup.inclusion hZH) χ

/-- The whole replacement group is a special case, without a change to the
top-subgroup type. -/
theorem liesAbove_nu_iff_eta_in_ambient (χ : Irr A) :
    Irr.LiesAbove D.C.subtype (Irr.ofOrdinary D.nu) χ ↔
      Irr.LiesAbove Z.subtype (Irr.ofOrdinary η) χ :=
  D.liesAbove_nu_iff_eta Z.subtype χ

end LadischReplacement.Data
end Feit
