import Feit.UniversalIntermediateCover
import Feit.SimpleProductAutomorphisms

/-!
# Universal-cover input for an arbitrary central quotient

A central quotient of the universal perfect cover of a centerless group has
the same cover. The map to the centerless group is constructed, rather than
added as a compatibility assumption. This applies to the nonabelian simple
group in round08 `elem:universal-pullback`.
-/

noncomputable section
namespace Feit.UniversalPerfectCentralCover

universe u
variable {U G S : Type u} [Group U] [Group G] [Group S]
variable (C : UniversalPerfectCentralCover U S)

theorem center_le_projection_kernel (hS : Subgroup.center S = ⊥) :
    Subgroup.center U ≤ C.projection.ker := by
  intro u hu
  have h : C.projection u ∈ Subgroup.center S := by
    apply Subgroup.mem_center_iff.mpr
    intro s
    obtain ⟨v, rfl⟩ := C.surjective s
    exact (map_mul C.projection v u).symm.trans
      ((congrArg C.projection (Subgroup.mem_center_iff.mp hu v)).trans
        (map_mul C.projection u v))
  simpa [hS] using h

theorem center_eq_projection_kernel (hS : Subgroup.center S = ⊥) :
    Subgroup.center U = C.projection.ker :=
  le_antisymm (C.center_le_projection_kernel hS) C.central_kernel

/-- The simple quotient map induced through the given central quotient. -/
def quotientProjection (hS : Subgroup.center S = ⊥)
    (π : U →* G) (hπ : Function.Surjective π)
    (hc : π.ker ≤ Subgroup.center U) : G →* S :=
  π.liftOfSurjective hπ ⟨C.projection, hc.trans (C.center_le_projection_kernel hS)⟩

@[simp] theorem quotientProjection_apply (hS : Subgroup.center S = ⊥)
    (π : U →* G) (hπ : Function.Surjective π)
    (hc : π.ker ≤ Subgroup.center U) (u : U) :
    C.quotientProjection hS π hπ hc (π u) = C.projection u :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

theorem quotientProjection_comp (hS : Subgroup.center S = ⊥)
    (π : U →* G) (hπ : Function.Surjective π)
    (hc : π.ker ≤ Subgroup.center U) :
    (C.quotientProjection hS π hπ hc).comp π = C.projection := by
  ext u
  exact C.quotientProjection_apply hS π hπ hc u

theorem quotientProjection_central_kernel (hS : Subgroup.center S = ⊥)
    (π : U →* G) (hπ : Function.Surjective π)
    (hc : π.ker ≤ Subgroup.center U) :
    (C.quotientProjection hS π hπ hc).ker ≤ Subgroup.center G := by
  intro g hg
  obtain ⟨u, rfl⟩ := hπ g
  have hu : u ∈ C.projection.ker := by
    simpa using hg
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨v, rfl⟩ := hπ g
  exact (map_mul π v u).symm.trans
    ((congrArg π (Subgroup.mem_center_iff.mp (C.central_kernel hu) v)).trans
      (map_mul π u v))

/-- Universality over the central quotient follows from the original cover. -/
def overCentralQuotient (hS : Subgroup.center S = ⊥)
    (π : U →* G) (hπ : Function.Surjective π)
    (hc : π.ker ≤ Subgroup.center U) : UniversalPerfectCentralCover U G :=
  C.overIntermediate π hπ (C.quotientProjection hS π hπ hc)
    (C.quotientProjection_central_kernel hS π hπ hc)
    (C.quotientProjection_comp hS π hπ hc)

@[simp] theorem overCentralQuotient_projection (hS : Subgroup.center S = ⊥)
    (π : U →* G) (hπ : Function.Surjective π)
    (hc : π.ker ≤ Subgroup.center U) :
    (C.overCentralQuotient hS π hπ hc).projection = π := rfl

/-- The exact nonabelian-simple input in the source lemma suffices. -/
def overSimpleCentralQuotient [Finite S] [IsSimpleGroup S]
    (hna : ∃ x y : S, x * y ≠ y * x)
    (π : U →* G) (hπ : Function.Surjective π)
    (hc : π.ker ≤ Subgroup.center U) : UniversalPerfectCentralCover U G :=
  C.overCentralQuotient (SimpleProductAutomorphisms.center_eq_bot hna) π hπ hc

@[simp] theorem overSimpleCentralQuotient_projection [Finite S] [IsSimpleGroup S]
    (hna : ∃ x y : S, x * y ≠ y * x)
    (π : U →* G) (hπ : Function.Surjective π)
    (hc : π.ker ≤ Subgroup.center U) :
    (C.overSimpleCentralQuotient hna π hπ hc).projection = π := rfl

end Feit.UniversalPerfectCentralCover
