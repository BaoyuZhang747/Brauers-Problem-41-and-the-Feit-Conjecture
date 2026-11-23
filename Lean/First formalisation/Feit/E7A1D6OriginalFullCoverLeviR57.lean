import Feit.E7A1D6OriginalCoverUnipotentR57
import Mathlib.Algebra.Group.Subgroup.Map

/-! Restrict ONE actual ambient cover identification to the literal full Levi
preimage. The identification with Gsc^F and its natural central-isogeny square
are precise original-model data. The local equivalence and adjoint map square
are deductions. The full Levi is not replaced by its derived D4 subgroup;
no surjectivity onto all adjoint rational points is used. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalFullCoverLeviR57

variable {U SC G : Type*} [Group U] [Group SC] [Group G]
  (projection : U →* G) (q : SC →* G) (e : U ≃* SC)
  (hsquare : ∀ u, q (e u) = projection u) (L : Subgroup G)

include hsquare in
/-- The same ambient square identifies the two full preimages. -/
theorem preimage_map :
    (L.comap projection).map e.toMonoidHom = L.comap q := by
  apply le_antisymm
  · rintro x ⟨y, hy, rfl⟩
    change q (e y) ∈ L
    rw [hsquare]
    exact hy
  · intro x hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    change projection (e.symm x) ∈ L
    rw [← hsquare, e.apply_symm_apply]
    exact hx

/-- The literal full Levi preimage equivalence, induced by the ambient one. -/
def fullLeviEquiv : L.comap projection ≃* L.comap q :=
  (e.subgroupMap (L.comap projection)).trans
    (MulEquiv.subgroupCongr (preimage_map projection q e hsquare L))

/-- Both natural finite-point projections agree on that same restriction. -/
theorem projection_eq (x : L.comap projection) :
    q.subgroupComap L (fullLeviEquiv projection q e hsquare L x) =
      projection.subgroupComap L x := by
  apply Subtype.ext
  change q (e x.val) = projection x.val
  exact hsquare x.val

include e hsquare in
/-- Apply the precise unipotent source on the full algebraic Levi preimage;
the character and its exact trace on the original cover preimage are derived. -/
theorem original_cover_character {A : Type*} [Group A]
    (adjoint : L →* A) (unipotent : Set (A → ℂ))
    (hsource : E7A1D6OriginalCoverUnipotentR57.UnipotentPullbackInput
      (adjoint.comp (q.subgroupComap L)) unipotent)
    (psi : Irr A) (hpsi : (psi : A → ℂ) ∈ unipotent) :
    ∃ coverPsi : Irr (L.comap projection),
      ∀ x, psi (adjoint (projection.subgroupComap L x)) = coverPsi x := by
  apply E7A1D6OriginalCoverUnipotentR57.original_cover_character
    (adjoint.comp (q.subgroupComap L)) unipotent hsource
    (fullLeviEquiv projection q e hsquare L)
    (adjoint.comp (projection.subgroupComap L)) _ psi hpsi
  intro x
  exact congrArg adjoint (projection_eq projection q e hsquare L x)

end Feit.E7A1D6OriginalFullCoverLeviR57
