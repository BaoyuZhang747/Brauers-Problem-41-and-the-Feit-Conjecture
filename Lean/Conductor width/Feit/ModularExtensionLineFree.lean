import Feit.ModularInertiaExtensionUniqueness

/-!
# Quotient-line twists act freely on actual inertia extensions

An actual scalar-return intertwiner is a normal-module endomorphism. Schur's
lemma makes it a nonzero scalar, which forces the returning line to be trivial.
Together with actual inertia induction uniqueness, this proves the corresponding
freeness upstairs in arbitrary characteristic. No modular trace test is used.
-/

noncomputable section
namespace Feit.ModularExtensionLineFree

open Representation

variable {K H N V : Type*} [Field K] [IsAlgClosed K] [Group H] [Group N]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (j : N →* H) (X : Representation K H V) [IsIrreducible (X.comp j)]

/-- A genuine scalar-return equivalence on a simple normal restriction has
trivial quotient line, even in modular characteristic. -/
theorem line_eq_one_of_intertwiner (ℓ : H →* Kˣ)
    (hℓ : ∀ n : N, ℓ (j n) = 1) (e : V ≃ₗ[K] V)
    (he : ∀ h v, e (X h v) = (ℓ h : K) • X h (e v)) : ℓ = 1 := by
  let f : IntertwiningMap (X.comp j) (X.comp j) :=
    ⟨e.toLinearMap, fun n => by
      apply LinearMap.ext
      intro v
      change e (X (j n) v) = X (j n) (e v)
      simpa only [hℓ n, Units.val_one, one_smul] using he (j n) v⟩
  obtain ⟨c, hc⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := X.comp j) |>.2 f
  have hcv (v : V) : e v = c • v := by
    have h := congrArg (fun t : IntertwiningMap (X.comp j) (X.comp j) => t v) hc
    exact h.symm
  let : Nontrivial (Representation.asModule (X.comp j)) :=
    IsSimpleModule.nontrivial (MonoidAlgebra K N) _
  let : Nontrivial V := (Representation.asModuleEquiv (X.comp j)).symm.toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hc0 : c ≠ 0 := by
    intro hz
    have hev : e v = e 0 := by simp only [hcv, hz, zero_smul]
    exact hv (e.injective hev)
  apply MonoidHom.ext
  intro h
  apply Units.ext
  change (ℓ h : K) = 1
  have hh := he h (X h⁻¹ v)
  rw [X.self_inv_apply, hcv, hcv, map_smul, X.self_inv_apply, smul_smul] at hh
  have hs : c = (ℓ h : K) * c := (smul_left_injective K hv) hh
  exact (mul_right_cancel₀ hc0 (by simpa using hs.symm : (ℓ h : K) * c = 1 * c))

variable (Y : Representation K H V)

/-- Operator-level scalar twisting, with an actual representation equivalence,
forces the twisting line to be trivial. -/
theorem line_eq_one_of_equiv (ℓ : H →* Kˣ)
    (hℓ : ∀ n : N, ℓ (j n) = 1)
    (hTwist : ∀ h : H, Y h = (ℓ h : K) • X h)
    (e : Equiv X Y) : ℓ = 1 := by
  apply line_eq_one_of_intertwiner j X ℓ hℓ e.toLinearEquiv
  intro h v
  have he := LinearMap.congr_fun (e.isIntertwining' h) v
  change e.toLinearEquiv (X h v) = Y h (e.toLinearEquiv v) at he
  simpa only [hTwist, LinearMap.smul_apply] using he

end Feit.ModularExtensionLineFree

namespace Feit.ModularInertiaExtensionUniqueness

open Representation

variable {K G V : Type*} [Field K] [IsAlgClosed K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (H N : Subgroup G) [N.Normal] (hNH : N ≤ H)
  (X Y : Representation K H V)
  [IsIrreducible (X.comp (Subgroup.inclusion hNH))]
  [IsIrreducible X] [IsIrreducible Y] [H.FiniteIndex]

/-- Quotient-line twisting remains free after actual inertia induction. -/
theorem line_eq_one_of_induction_equiv (ℓ : H →* Kˣ)
    (hℓ : ∀ n : N, ℓ (Subgroup.inclusion hNH n) = 1)
    (hTwist : ∀ h : H, Y h = (ℓ h : K) • X h)
    (hInertia : NormalRepresentationInertia.inertia N
      (X.comp (Subgroup.inclusion hNH)) = H)
    (F : Equiv (ind H.subtype X) (ind H.subtype Y)) : ℓ = 1 := by
  have hNormal : Nonempty (Equiv (X.comp (Subgroup.inclusion hNH))
      (Y.comp (Subgroup.inclusion hNH))) := by
    refine ⟨Representation.Equiv.mk (LinearEquiv.refl K V) ?_⟩
    intro n
    ext v
    change X (Subgroup.inclusion hNH n) v = Y (Subgroup.inclusion hNH n) v
    simp only [hTwist, hℓ, Units.val_one, one_smul]
  obtain ⟨e⟩ := nonempty_equiv_of_induction_equiv H N hNH X Y hInertia hNormal F
  exact ModularExtensionLineFree.line_eq_one_of_equiv (Subgroup.inclusion hNH)
    X Y ℓ hℓ hTwist e

theorem not_induction_equiv_of_nontrivial_line (ℓ : H →* Kˣ)
    (hℓ : ∀ n : N, ℓ (Subgroup.inclusion hNH n) = 1)
    (hTwist : ∀ h : H, Y h = (ℓ h : K) • X h)
    (hInertia : NormalRepresentationInertia.inertia N
      (X.comp (Subgroup.inclusion hNH)) = H)
    (hne : ℓ ≠ 1) : ¬ Nonempty (Equiv (ind H.subtype X) (ind H.subtype Y)) := by
  rintro ⟨F⟩
  exact hne (line_eq_one_of_induction_equiv H N hNH X Y ℓ hℓ hTwist hInertia F)

/-- The same freeness statement for an actual character of the inertia quotient. -/
theorem quotient_line_eq_one_of_induction_equiv (ℓ : H ⧸ N.subgroupOf H →* Kˣ)
    (hTwist : ∀ h : H, Y h = (ℓ (QuotientGroup.mk' (N.subgroupOf H) h) : K) • X h)
    (hInertia : NormalRepresentationInertia.inertia N
      (X.comp (Subgroup.inclusion hNH)) = H)
    (F : Equiv (ind H.subtype X) (ind H.subtype Y)) : ℓ = 1 := by
  have h := line_eq_one_of_induction_equiv H N hNH X Y
    (ℓ.comp (QuotientGroup.mk' (N.subgroupOf H))) (fun n => ?_) hTwist hInertia F
  · apply MonoidHom.ext
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf H) q
    exact congrArg (fun f : H →* Kˣ => f g) h
  · have hn : QuotientGroup.mk' (N.subgroupOf H) (Subgroup.inclusion hNH n) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr n.property
    simp only [MonoidHom.comp_apply, hn, map_one]

end Feit.ModularInertiaExtensionUniqueness
