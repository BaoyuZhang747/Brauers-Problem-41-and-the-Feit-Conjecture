import Feit.IsotypicStabilizerTraceR2
import Feit.CoefficientSemilinearReturn

/-!
# Actual automorphism and coefficient transport of the isotypic subspace

The explicit character projector commutes with the supplied actual upper
intertwiner. Its restriction is consequently a lower intertwiner on the real
isotypic subspace. No subspace-stability or lower-return conclusion is assumed.
-/

noncomputable section
open scoped Classical

namespace Feit.IsotypicSubspaceTransportR2

open Representation IsotypicStabilizerTraceR2

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {A V W : Type} [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local instance (U : Subgroup A) : Fintype U := Fintype.ofFinite U

theorem projector_apply (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U) (v : V) :
    projector ρ U η v = (η 1 / (Nat.card U : ℂ)) • ∑ u : U, η u⁻¹ • ρ u v := by
  have hη : η.realization.representation.character = (η : U → ℂ) := η.realization_character
  simp only [projector, IsotypicCharacterProjectorR2.operator, hη,
    LinearMap.smul_apply, LinearMap.sum_apply, MonoidHom.comp_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The literal projector is natural for an actual semilinear intertwiner
when the coefficient and group actions agree on the prescribed character. -/
theorem projector_semilinear (ρ : Representation ℂ A V) (τ : Representation ℂ A W)
    (U : Subgroup A) (η : Irr U) (γ : ℂ ≃+* ℂ) (a : MulAut U)
    (e : V ≃ₛₗ[RingHomClass.toRingHom γ] W)
    (hη : ∀ u : U, γ (η u) = η (a u))
    (he : ∀ (u : U) (v : V), e (ρ u v) = τ (a u) (e v)) (v : V) :
    e (projector ρ U η v) = projector τ U η (e v) := by
  rw [projector_apply, projector_apply, map_smulₛₗ, map_sum]
  have hc : γ (η 1 / (Nat.card U : ℂ)) = η 1 / (Nat.card U : ℂ) := by
    simp only [Irr.apply_one, map_div₀, map_natCast]
  rw [show RingHomClass.toRingHom γ (η 1 / (Nat.card U : ℂ)) =
    η 1 / (Nat.card U : ℂ) from hc]
  congr 1
  simp only [map_smulₛₗ, he]
  refine Fintype.sum_equiv a.toEquiv _ _ ?_
  intro u
  change γ (η u⁻¹) • τ (a u) (e v) = η (a u)⁻¹ • τ (a u) (e v)
  rw [hη, map_inv]

theorem map_mem_space (ρ : Representation ℂ A V) (τ : Representation ℂ A W)
    (U : Subgroup A) (η : Irr U) (γ : ℂ ≃+* ℂ) (a : MulAut U)
    (e : V ≃ₛₗ[RingHomClass.toRingHom γ] W)
    (hη : ∀ u : U, γ (η u) = η (a u))
    (he : ∀ (u : U) (v : V), e (ρ u v) = τ (a u) (e v))
    {v : V} (hv : v ∈ space ρ U η) : e v ∈ space τ U η := by
  obtain ⟨w, rfl⟩ := hv
  exact ⟨e w, (projector_semilinear ρ τ U η γ a e hη he w).symm⟩

theorem symm_mem_space (ρ : Representation ℂ A V) (τ : Representation ℂ A W)
    (U : Subgroup A) (η : Irr U) (γ : ℂ ≃+* ℂ) (a : MulAut U)
    (e : V ≃ₛₗ[RingHomClass.toRingHom γ] W)
    (hη : ∀ u : U, γ (η u) = η (a u))
    (he : ∀ (u : U) (v : V), e (ρ u v) = τ (a u) (e v))
    {w : W} (hw : w ∈ space τ U η) : e.symm w ∈ space ρ U η := by
  obtain ⟨z, rfl⟩ := hw
  refine ⟨e.symm z, ?_⟩
  apply e.injective
  rw [e.apply_symm_apply, projector_semilinear ρ τ U η γ a e hη he,
    e.apply_symm_apply]

/-- Restricting the actual upper semilinear equivalence gives an actual
semilinear equivalence between the two isotypic subspaces. -/
def spaceEquiv (ρ : Representation ℂ A V) (τ : Representation ℂ A W)
    (U : Subgroup A) (η : Irr U) (γ : ℂ ≃+* ℂ) (a : MulAut U)
    (e : V ≃ₛₗ[RingHomClass.toRingHom γ] W)
    (hη : ∀ u : U, γ (η u) = η (a u))
    (he : ∀ (u : U) (v : V), e (ρ u v) = τ (a u) (e v)) :
    space ρ U η ≃ₛₗ[RingHomClass.toRingHom γ] space τ U η where
  toFun v := ⟨e v, map_mem_space ρ τ U η γ a e hη he v.property⟩
  invFun w := ⟨e.symm w, symm_mem_space ρ τ U η γ a e hη he w.property⟩
  left_inv v := by apply Subtype.ext; exact e.symm_apply_apply v
  right_inv w := by apply Subtype.ext; exact e.apply_symm_apply w
  map_add' v w := by apply Subtype.ext; exact e.map_add v w
  map_smul' c v := by apply Subtype.ext; exact e.map_smulₛₗ c v

/-- The same upper intertwiner supplies the lower intertwiner after restriction;
the lower relation is proved by the actual inclusion of the isotypic space. -/
theorem spaceEquiv_intertwines (ρ : Representation ℂ A V) (τ : Representation ℂ A W)
    (U : Subgroup A) (η : Irr U) (γ : ℂ ≃+* ℂ) (a : MulAut U)
    (e : V ≃ₛₗ[RingHomClass.toRingHom γ] W)
    (hη : ∀ u : U, γ (η u) = η (a u))
    (he : ∀ (u : U) (v : V), e (ρ u v) = τ (a u) (e v))
    (b : stabilizer U η →* stabilizer U η)
    (hupper : ∀ (y : stabilizer U η) (v : V),
      e (ρ (inclusion U η y) v) = τ (inclusion U η (b y)) (e v))
    (y : stabilizer U η) (v : space ρ U η) :
    spaceEquiv ρ τ U η γ a e hη he (representation ρ U η y v) =
      representation τ U η (b y) (spaceEquiv ρ τ U η γ a e hη he v) := by
  apply Subtype.ext
  exact hupper y v

section Coordinates

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Entrywise coefficient conjugation transports the actual isotypic subspace
whenever the automorphism fixes the values of `η`. -/
def coefficientSpaceEquiv (ρ : Representation ℂ A (ι → ℂ))
    (U : Subgroup A) (η : Irr U) (γ : ℂ ≃+* ℂ)
    (hη : ∀ u : U, γ (η u) = η u) :
    space ρ U η ≃ₛₗ[RingHomClass.toRingHom γ]
      space (coordinateScalarExtension γ.toRingHom ρ) U η :=
  spaceEquiv ρ (coordinateScalarExtension γ.toRingHom ρ) U η γ 1
    (coordinateSemilinear γ) hη (fun u v => coordinateSemilinear_intertwines γ ρ u v)

end Coordinates

omit [Finite A] in
/-- An actual conjugating unit gives the corresponding ordinary intertwiner. -/
theorem unit_intertwines (ρ : Representation ℂ A V) (U : Subgroup A)
    (a : MulAut U) (T : (Module.End ℂ V)ˣ)
    (hT : ∀ u : U, (T : Module.End ℂ V) * ρ u * ↑T⁻¹ = ρ (a u))
    (u : U) (v : V) : (LinearMap.GeneralLinearGroup.toLinearEquiv T) (ρ u v) = ρ (a u) ((LinearMap.GeneralLinearGroup.toLinearEquiv T) v) := by
  have h := congrArg (fun f : Module.End ℂ V => f * (T : Module.End ℂ V)) (hT u)
  simp only [mul_assoc, Units.inv_mul, mul_one] at h
  exact LinearMap.congr_fun h v

/-- The actual upper conjugating unit commutes with the explicit projector. -/
theorem unit_projector_commutes (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    (a : MulAut U) (T : (Module.End ℂ V)ˣ)
    (hη : ∀ u : U, η (a u) = η u)
    (hT : ∀ u : U, (T : Module.End ℂ V) * ρ u * ↑T⁻¹ = ρ (a u)) :
    (T : Module.End ℂ V).comp (projector ρ U η) =
      (projector ρ U η).comp (T : Module.End ℂ V) := by
  ext v
  exact projector_semilinear ρ ρ U η (RingEquiv.refl ℂ) a (LinearMap.GeneralLinearGroup.toLinearEquiv T)
    (fun u => (hη u).symm) (unit_intertwines ρ U a T hT) v

/-- The actual upper conjugating unit restricts to an automorphism of the
isotypic space, with no stability assumption. -/
def unitSpaceEquiv (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    (a : MulAut U) (T : (Module.End ℂ V)ˣ)
    (hη : ∀ u : U, η (a u) = η u)
    (hT : ∀ u : U, (T : Module.End ℂ V) * ρ u * ↑T⁻¹ = ρ (a u)) :
    space ρ U η ≃ₗ[ℂ] space ρ U η :=
  spaceEquiv ρ ρ U η (RingEquiv.refl ℂ) a (LinearMap.GeneralLinearGroup.toLinearEquiv T)
    (fun u => (hη u).symm) (unit_intertwines ρ U a T hT)

section UpperAction

variable {H : Type} [Group H]

theorem action_space_stable (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    (R : Representation ℂ H V) (a : H →* MulAut U)
    (hη : ∀ (h : H) (u : U), η (a h u) = η u)
    (hR : ∀ (h : H) (u : U), R h * ρ u = ρ (a h u) * R h) (h : H) :
    space ρ U η ≤ (space ρ U η).comap (R h) := by
  rintro _ ⟨v, rfl⟩
  refine ⟨R h v, ?_⟩
  have he : ∀ (u : U) (v : V),
      (LinearMap.GeneralLinearGroup.toLinearEquiv (R.asGroupHom h)) (ρ u v) =
        ρ (a h u) ((LinearMap.GeneralLinearGroup.toLinearEquiv (R.asGroupHom h)) v) := by
    intro u v
    exact LinearMap.congr_fun (hR h u) v
  exact (projector_semilinear ρ ρ U η (RingEquiv.refl ℂ) (a h)
    (LinearMap.GeneralLinearGroup.toLinearEquiv (R.asGroupHom h)) (fun u => (hη h u).symm) he v).symm

/-- An actual upper group action implementing character-preserving
automorphisms restricts to the isotypic subspace. -/
def actionRepresentation (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    (R : Representation ℂ H V) (a : H →* MulAut U)
    (hη : ∀ (h : H) (u : U), η (a h u) = η u)
    (hR : ∀ (h : H) (u : U), R h * ρ u = ρ (a h u) * R h) :
    Representation ℂ H (space ρ U η) :=
  R.subrepresentation (space ρ U η) (action_space_stable ρ U η R a hη hR)

/-- Restriction preserves the very same return scalar from the upper action.
All lower actions are constructed from their actual automorphism intertwiners. -/
theorem common_lower_return (ρ : Representation ℂ A V) (τ : Representation ℂ A W)
    (U : Subgroup A) (η : Irr U) (γ : ℂ ≃+* ℂ) (a : MulAut U)
    (e : V ≃ₛₗ[RingHomClass.toRingHom γ] W)
    (hη : ∀ u : U, γ (η u) = η (a u))
    (he : ∀ (u : U) (v : V), e (ρ u v) = τ (a u) (e v))
    (R : Representation ℂ H V) (Q : Representation ℂ H W)
    (aR aQ : H →* MulAut U)
    (hηR : ∀ (h : H) (u : U), η (aR h u) = η u)
    (hηQ : ∀ (h : H) (u : U), η (aQ h u) = η u)
    (hR : ∀ (h : H) (u : U), R h * ρ u = ρ (aR h u) * R h)
    (hQ : ∀ (h : H) (u : U), Q h * τ u = τ (aQ h u) * Q h)
    (ν : H →* ℂˣ)
    (hupper : ∀ (h : H) (v : V), e (R h v) = (ν h : ℂ) • Q h (e v))
    (h : H) (v : space ρ U η) :
    spaceEquiv ρ τ U η γ a e hη he (actionRepresentation ρ U η R aR hηR hR h v) =
      (ν h : ℂ) • actionRepresentation τ U η Q aQ hηQ hQ h
        (spaceEquiv ρ τ U η γ a e hη he v) := by
  apply Subtype.ext
  exact hupper h v

end UpperAction

end Feit.IsotypicSubspaceTransportR2
