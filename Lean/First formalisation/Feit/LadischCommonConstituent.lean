import Feit.LadischConstituents
import Feit.PrimitiveHomogeneous

/-!
# A shared normal constituent identifies the prescribed replacement character

For a normal subgroup, the literal induction orbit sum and irreducible
orthogonality show that every constituent of an irreducible induced character
is conjugate to the inducing character. Its induction is therefore the same
prescribed character. Applied to the invariant Ladisch character, this proves
the common-constituent step at `parts/reduction.tex:458--461`.

No constituent-orbit theorem, same-character conclusion, or additional
Clifford input is assumed.
-/

noncomputable section
open scoped BigOperators

namespace Feit

section NormalInduction

variable {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [H.Normal]

/-- Any constituent of the restriction of an actual irreducible induced
character is an ambient conjugate of the inducing character. -/
theorem conjugate_of_constituent_of_normal_induction
    (ν δ : OrdinaryIrreducibleCharacter H) (η : OrdinaryIrreducibleCharacter G)
    (hη : η.character = inducedCharacterFunction H ν.character)
    (hδ : ∃ f : Representation.IntertwiningMap δ.representation
      (η.representation.comp H.subtype), f ≠ 0) :
    ∃ g : G, (NormalInductionCriterion.conjugate H ν g).character = δ.character := by
  classical
  have hp := (characterInnerProduct_ne_zero_iff_nonzero_intertwiner
    δ.representation (η.representation.comp H.subtype)).mpr hδ
  have hres : Representation.character (η.representation.comp H.subtype) =
      fun h => (Nat.card H : ℂ)⁻¹ *
        ∑ g : G, (NormalInductionCriterion.conjugate H ν g).character h := by
    funext h
    change η.character (h : G) = _
    rw [hη]
    exact NormalInductionCriterion.induced_restriction H ν.character h
  rw [hres, characterInnerProduct_comm, inner_left_mul H, inner_left_sum H] at hp
  by_contra hn
  push Not at hn
  apply hp
  have hz : (∑ g : G, characterInnerProduct
      (NormalInductionCriterion.conjugate H ν g).character δ.character) = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    rw [NormalInductionCriterion.inner_irreducible H]
    exact if_neg (fun h => hn g h.symm)
  exact (congrArg (fun z : ℂ => (Nat.card H : ℂ)⁻¹ * z) hz).trans (mul_zero _)

/-- Every such constituent induces to the same prescribed irreducible trace.
This follows from the proved orbit criterion, not from a Clifford input. -/
theorem induced_eq_of_constituent_of_normal_induction
    (ν δ : OrdinaryIrreducibleCharacter H) (η : OrdinaryIrreducibleCharacter G)
    (hη : η.character = inducedCharacterFunction H ν.character)
    (hδ : ∃ f : Representation.IntertwiningMap δ.representation
      (η.representation.comp H.subtype), f ≠ 0) :
    η.character = inducedCharacterFunction H δ.character :=
  hη.trans ((NormalInductionCriterion.induced_eq_iff_conjugate H ν δ).mpr
    (conjugate_of_constituent_of_normal_induction H ν δ η hη hδ))

end NormalInduction

namespace LadischReplacement.Data

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
  {Z₀ : Subgroup G} [Z₀.Normal] {η₀ : OrdinaryIrreducibleCharacter Z₀}
  {Z : Subgroup A} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}
  (D : LadischReplacement.Data Z₀ η₀ Z η)

/-- Any actual constituent of `eta` on `C` detects precisely the same `eta`
in arbitrary finite-dimensional representations restricted through `Z`. -/
theorem nonzeroHom_common_iff_eta
    (δ : OrdinaryIrreducibleCharacter D.C)
    (hδ : ∃ f : Representation.IntertwiningMap δ.representation
      (η.representation.comp (Subgroup.inclusion D.C_le_Z)), f ≠ 0)
    {T W : Type*} [Group T] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (j : Z →* T) (σ : Representation ℂ T W) :
    (∃ f : Representation.IntertwiningMap δ.representation
      (σ.comp (j.comp (Subgroup.inclusion D.C_le_Z))), f ≠ 0) ↔
    (∃ f : Representation.IntertwiningMap η.representation (σ.comp j), f ≠ 0) := by
  let : Fintype Z := Fintype.ofFinite Z
  let e := Subgroup.subgroupOfEquivOfLe D.C_le_Z
  let δZ := δ.pullbackOfEquiv e
  have hδZ : ∃ f : Representation.IntertwiningMap δZ.representation
      (η.representation.comp (D.C.subgroupOf Z).subtype), f ≠ 0 :=
    (nonzero_intertwiner_comp_iff_of_surjective δ.representation
      (η.representation.comp (Subgroup.inclusion D.C_le_Z))
      e.toMonoidHom e.surjective).mpr hδ
  have hind := induced_eq_of_constituent_of_normal_induction (D.C.subgroupOf Z)
    D.nuInZ δZ η D.eta_induced_nuInZ hδZ
  exact (nonzero_intertwiner_comp_iff_of_surjective δ.representation
    (σ.comp (j.comp (Subgroup.inclusion D.C_le_Z))) e.toMonoidHom e.surjective).symm.trans
    (nonzeroHom_induced_iff (D.C.subgroupOf Z) δZ η hind (σ.comp j))

/-- The same-character detection statement on actual irreducible trace
functions, independent of all matrix realizations. -/
theorem liesAbove_common_iff_eta (δ : Irr D.C)
    (hδ : Irr.LiesAbove (Subgroup.inclusion D.C_le_Z) δ (Irr.ofOrdinary η))
    {T : Type*} [Group T] (j : Z →* T) (χ : Irr T) :
    Irr.LiesAbove (j.comp (Subgroup.inclusion D.C_le_Z)) δ χ ↔
      Irr.LiesAbove j (Irr.ofOrdinary η) χ := by
  have hδ' := (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations
    (Subgroup.inclusion D.C_le_Z) δ (Irr.ofOrdinary η)
    δ.realization.representation η.representation δ.realization_character rfl).mp hδ
  rw [Irr.liesAbove_iff_nonzero_intertwiner_of_realizations
    (j.comp (Subgroup.inclusion D.C_le_Z)) δ χ
    δ.realization.representation χ.realization.representation
      δ.realization_character χ.realization_character,
    Irr.liesAbove_iff_nonzero_intertwiner_of_realizations
    j (Irr.ofOrdinary η) χ η.representation χ.realization.representation
      rfl χ.realization_character]
  exact D.nonzeroHom_common_iff_eta δ.realization hδ' j χ.realization.representation

private theorem pairing_const_mul_right {T : Type*} [Group T] [Finite T]
    (θ χ : T → ℂ) (a : ℂ) :
    characterInnerProduct θ (fun t => a * χ t) = a * characterInnerProduct θ χ := by
  classical
  unfold characterInnerProduct
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  ring

/-- Every constituent of an irreducible above invariant `eta`, on the smaller
normal subgroup `C`, already occurs in `eta` itself. Homogeneity is derived
from the actual invariant constituent evaluation theorem. -/
theorem constituent_of_above_eta (Ξ : Irr A)
    (hΞ : Irr.LiesAbove Z.subtype (Irr.ofOrdinary η) Ξ)
    (δ : Irr D.C) (hδ : Irr.LiesAbove D.C.subtype δ Ξ) :
    Irr.LiesAbove (Subgroup.inclusion D.C_le_Z) δ (Irr.ofOrdinary η) := by
  have hΞ' := (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations
    Z.subtype (Irr.ofOrdinary η) Ξ η.representation Ξ.realization.representation
    rfl Ξ.realization_character).mp hΞ
  obtain ⟨m, _, hm⟩ := PrimitiveHomogeneous.homogeneous_of_invariant_constituent
    Z Ξ.realization η hΞ' D.eta_invariant
  have hchar : ((Ξ : A → ℂ) ∘ D.C.subtype) =
      fun c => (m : ℂ) * η.character (Subgroup.inclusion D.C_le_Z c) := by
    funext c
    rw [← Ξ.realization_character]
    exact hm (Subgroup.inclusion D.C_le_Z c)
  change characterInnerProduct (δ : D.C → ℂ)
    ((Ξ : A → ℂ) ∘ D.C.subtype) ≠ 0 at hδ
  rw [hchar, pairing_const_mul_right] at hδ
  exact fun hz => hδ ((congrArg (fun z : ℂ => (m : ℂ) * z) hz).trans (mul_zero _))

/-- The literal shared-constituent step of `red:primitive`: an arbitrary
common `C` constituent of `Xi` and `Psi` makes `Psi` lie above the same `eta`.
The intermediate group need only contain `Z`. -/
theorem common_constituent_liesAbove_eta (Ξ : Irr A)
    (hΞ : Irr.LiesAbove Z.subtype (Irr.ofOrdinary η) Ξ)
    (H : Subgroup A) (hZH : Z ≤ H) (Ψ : Irr H)
    (hcommon : ∃ δ : Irr D.C, Irr.LiesAbove D.C.subtype δ Ξ ∧
      Irr.LiesAbove (Subgroup.inclusion (D.C_le_Z.trans hZH)) δ Ψ) :
    Irr.LiesAbove (Subgroup.inclusion hZH) (Irr.ofOrdinary η) Ψ := by
  obtain ⟨δ, hδΞ, hδΨ⟩ := hcommon
  exact (D.liesAbove_common_iff_eta δ (D.constituent_of_above_eta Ξ hΞ δ hδΞ)
    (Subgroup.inclusion hZH) Ψ).mp hδΨ

end LadischReplacement.Data
end Feit
