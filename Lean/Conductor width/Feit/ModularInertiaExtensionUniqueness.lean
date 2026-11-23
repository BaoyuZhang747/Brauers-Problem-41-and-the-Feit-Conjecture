import Feit.CoinductionExtensionUniqueness
import Feit.NormalRepresentationInertia
import Feit.FiniteIndexInductionEquiv

/-!
# Distinct actual inertia extensions have distinct inductions

The subgroup is the literal stabilizer of a normal representation's equivalence
class. The result is valid in arbitrary characteristic. It is the uniqueness
step for the cyclic modular extension torsor; no Brauer-character equality is
used to identify modules.
-/

noncomputable section
namespace Feit.ModularInertiaExtensionUniqueness

open Representation

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (H N : Subgroup G) [N.Normal] (hNH : N ≤ H)
  (X : Representation K H V) (Y : Representation K H W)

/-- Every element of the group carrying an extension stabilizes the class of its
normal restriction, by that element's actual representation operator. -/
theorem subgroup_le_inertia :
    H ≤ NormalRepresentationInertia.inertia N (X.comp (Subgroup.inclusion hNH)) := by
  intro h hh
  let h' : H := ⟨h, hh⟩
  refine ⟨Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (X h') (X h'⁻¹) ?_ ?_) ?_⟩
  · ext v
    change X h' (X h'⁻¹ v) = v
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  · ext v
    change X h'⁻¹ (X h' v) = v
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  · intro n
    apply LinearMap.ext
    intro v
    change X h' (X (Subgroup.inclusion hNH n) v) =
      X (Subgroup.inclusion hNH (MulAut.conjNormal h n)) (X h' v)
    simp only [← Module.End.mul_apply, ← map_mul]
    congr 2
    apply Subtype.ext
    change h * (n : G) = (h * (n : G) * h⁻¹) * h
    group

/-- Equality with the actual inertia subgroup yields the outside-class
separation used by the supported-function calculation. -/
theorem outside_separation
    (hInertia : NormalRepresentationInertia.inertia N
      (X.comp (Subgroup.inclusion hNH)) ≤ H)
    (hNormal : Nonempty (Equiv (X.comp (Subgroup.inclusion hNH))
      (Y.comp (Subgroup.inclusion hNH)))) :
    ∀ g : G, g ∉ H → ¬ Nonempty (Equiv (X.comp (Subgroup.inclusion hNH))
      (Y.comp (CoinductionSupport.conjugateInclusion H N hNH g))) := by
  rintro g hg ⟨e⟩
  obtain ⟨eXY⟩ := hNormal
  have eY := NormalRepresentationInertia.conjugateEquiv N eXY g
  have eg : Equiv (X.comp (Subgroup.inclusion hNH))
      (NormalRepresentationInertia.conjugate N (X.comp (Subgroup.inclusion hNH)) g) :=
    e.trans eY.symm
  exact hg (hInertia ⟨eg⟩)

variable [FiniteDimensional K V] [FiniteDimensional K W]
  [IsIrreducible (X.comp (Subgroup.inclusion hNH))]
  [IsIrreducible X] [IsIrreducible Y]

/-- Coinduction is injective on actual simple extensions of this normal module. -/
theorem nonempty_equiv_of_coinduction_equiv
    (hInertia : NormalRepresentationInertia.inertia N
      (X.comp (Subgroup.inclusion hNH)) = H)
    (hNormal : Nonempty (Equiv (X.comp (Subgroup.inclusion hNH))
      (Y.comp (Subgroup.inclusion hNH))))
    (F : Equiv (coind H.subtype X) (coind H.subtype Y)) : Nonempty (Equiv X Y) :=
  CoinductionExtensionUniqueness.nonempty_equiv_of_coinduction_equiv H N hNH X Y
    hNormal (outside_separation H N hNH X Y hInertia.le hNormal) F

variable [H.FiniteIndex]

/-- Distinct actual simple inertia extensions have distinct actual inductions. -/
theorem nonempty_equiv_of_induction_equiv
    (hInertia : NormalRepresentationInertia.inertia N
      (X.comp (Subgroup.inclusion hNH)) = H)
    (hNormal : Nonempty (Equiv (X.comp (Subgroup.inclusion hNH))
      (Y.comp (Subgroup.inclusion hNH))))
    (F : Equiv (ind H.subtype X) (ind H.subtype Y)) : Nonempty (Equiv X Y) := by
  apply nonempty_equiv_of_coinduction_equiv H N hNH X Y hInertia hNormal
  exact (FiniteIndexInductionEquiv.equiv H X).symm.trans
    (F.trans (FiniteIndexInductionEquiv.equiv H Y))

theorem not_equiv_induction_of_not_equiv
    (hInertia : NormalRepresentationInertia.inertia N
      (X.comp (Subgroup.inclusion hNH)) = H)
    (hNormal : Nonempty (Equiv (X.comp (Subgroup.inclusion hNH))
      (Y.comp (Subgroup.inclusion hNH))))
    (hne : ¬ Nonempty (Equiv X Y)) :
    ¬ Nonempty (Equiv (ind H.subtype X) (ind H.subtype Y)) := by
  rintro ⟨F⟩
  exact hne (nonempty_equiv_of_induction_equiv H N hNH X Y hInertia hNormal F)

end Feit.ModularInertiaExtensionUniqueness
