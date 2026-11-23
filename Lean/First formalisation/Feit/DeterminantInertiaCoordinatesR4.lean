import Feit.DeterminantRestrictionCountsR4

/-!
# Literal conjugation coordinates for determinant-kernel inertia

The inertia used in the restriction counts is exactly invariance of the
original subgroup character under actual ambient conjugation.  This makes
the kernel-coordinate identification explicit, without a freely supplied
action or a character-invariance hypothesis.
-/

noncomputable section
namespace Feit.DeterminantInertiaCoordinatesR4
open DeterminantRestrictionCountsR4

variable {G H A : Type} [Group G] [Group H] [Group A]
  (δ : G →* A) (j : H →* G) (hj : Function.Injective j)
  (hker : δ.ker = j.range)

/-- Actual ambient conjugation, on the original subgroup coordinates. -/
def conjugation (g : G) : MulAut H :=
  (kernelEquiv δ j hj hker).trans
    ((MulAut.conjNormal g).trans (kernelEquiv δ j hj hker).symm)

theorem conjugation_value (g : G) (x : H) :
    j (conjugation δ j hj hker g x) = g * j x * g⁻¹ := by
  change j ((kernelEquiv δ j hj hker).symm
    (MulAut.conjNormal g (kernelEquiv δ j hj hker x))) = _
  rw [kernelEquiv_symm_val]
  rfl

variable [Finite G]

/-- Representation inertia is exactly stabilization of the same original
character values under literal ambient conjugation. -/
theorem mem_inertia_iff_original_character (θ : Irr H) (g : G) :
    g ∈ inertia δ j hj hker θ ↔
      ∀ x : H, θ (conjugation δ j hj hker g x) = θ x := by
  change g ∈ NormalRepresentationInertia.inertia δ.ker
    (kernelCharacter δ j hj hker θ).realization.representation ↔ _
  rw [← OrdinaryCliffordOrbitR3.stabilizer_eq_inertia δ.ker
    (kernelCharacter δ j hj hker θ)]
  change Irr.automorphism (MulAut.conjNormal g) (kernelCharacter δ j hj hker θ) =
    kernelCharacter δ j hj hker θ ↔ _
  rw [Irr.automorphism_eq_self_iff]
  constructor
  · intro h x
    have he := h (kernelEquiv δ j hj hker x)
    simpa only [conjugation, MulEquiv.trans_apply,
      kernelCharacter, VirtualFiberProduct.pullbackIrr_apply,
      MulEquiv.symm_apply_apply] using he
  · intro h x
    obtain ⟨y, rfl⟩ := (kernelEquiv δ j hj hker).surjective x
    simpa only [conjugation, MulEquiv.trans_apply,
      kernelCharacter, VirtualFiberProduct.pullbackIrr_apply,
      MulEquiv.symm_apply_apply] using h y

variable [Finite H] [IsCyclic A] (hsurj : Function.Surjective δ)

include hsurj in
/-- A literal original-character form of the determinant annihilator
identity, for every actual occurring constituent. -/
theorem original_character_fixed_iff (χ : Irr G) (θ : Irr H)
    (hθ : Irr.LiesAbove j θ χ) (g : G) :
    (∀ x : H, θ (conjugation δ j hj hker g x) = θ x) ↔
      ∀ ℓ : A →* ℂˣ, χ.twist (ℓ.comp δ) = χ → ℓ (δ g) = 1 := by
  rw [← mem_inertia_iff_original_character δ j hj hker θ g]
  exact DeterminantRestrictionCountsR4.mem_inertia_iff δ j hj hker hsurj χ θ hθ g

end Feit.DeterminantInertiaCoordinatesR4
