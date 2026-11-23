import Feit.IdempotentEndomorphismCornerR2
import Feit.GroupAlgebraRepresentation
import Mathlib.RepresentationTheory.Intertwining

/-! The corner theorem for an actual group representation. A commuting
idempotent is a genuine self-intertwiner; its range is an actual submodule
of the associated group-algebra module and carries its literal group action.
No desired commuting algebra, scalar corner, or irreducibility is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.RepresentationIdempotentCornerR2

section Transport
variable {A B : Type*} [Semiring A] [Semiring B] (φ : A ≃+* B) (e : A)
  (he : IsIdempotentElem e)

include he in
theorem mapped_idempotent : IsIdempotentElem (φ e) := by
  change φ e * φ e = φ e
  rw [← map_mul, he.eq]

/-- Ring equivalences carry the actual corner to the actual image corner. -/
def cornerCongr : he.Corner ≃+* (mapped_idempotent φ e he).Corner where
  toFun x := ⟨φ x.val, by
    obtain ⟨y, hy⟩ := x.property
    exact ⟨φ y, by simpa only [map_mul] using congrArg φ hy⟩⟩
  invFun x := ⟨φ.symm x.val, by
    obtain ⟨y, hy⟩ := x.property
    refine ⟨φ.symm y, ?_⟩
    apply φ.injective
    simpa only [map_mul, φ.apply_symm_apply] using hy⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.val)
  right_inv x := Subtype.ext (φ.apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (φ.map_mul x.val y.val)
  map_add' x y := Subtype.ext (φ.map_add x.val y.val)
end Transport

section Representation
variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V) (e : Representation.IntertwiningMap ρ ρ)

abbrev moduleEnd : Module.End (MonoidAlgebra K G) ρ.asModule :=
  Representation.IntertwiningMap.equivAlgEnd ρ e

abbrev Range := LinearMap.range (moduleEnd ρ e)

/-- The group action on this actual group-algebra submodule. -/
abbrev rangeRepresentation : Representation K G (Range ρ e) :=
  GroupAlgebraRepresentation.representation (K := K) (G := G) (M := Range ρ e)

/-- Its literal inclusion into the original representation space. -/
def rangeEmbedding : Range ρ e →ₗ[K] V :=
  ρ.asModuleEquiv.toLinearMap.comp ((Range ρ e).subtype.restrictScalars K)

theorem rangeEmbedding_injective : Function.Injective (rangeEmbedding ρ e) :=
  ρ.asModuleEquiv.injective.comp Subtype.val_injective

/-- The image is the literal range of the original commuting linear map. -/
theorem rangeEmbedding_range : LinearMap.range (rangeEmbedding ρ e) =
    LinearMap.range e.toLinearMap := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := y.property
    exact ⟨ρ.asModuleEquiv z, congrArg ρ.asModuleEquiv hz⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨moduleEnd ρ e (ρ.asModuleEquiv.symm y), ρ.asModuleEquiv.symm y, rfl⟩, rfl⟩

/-- The range action is the restriction of the original group action. -/
theorem rangeEmbedding_action (g : G) (x : Range ρ e) :
    rangeEmbedding ρ e (rangeRepresentation ρ e g x) = ρ g (rangeEmbedding ρ e x) := by
  change ρ.asModuleEquiv (MonoidAlgebra.single g (1 : K) • x.val) =
    ρ g (ρ.asModuleEquiv x.val)
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single]
  simp

variable (he : IsIdempotentElem e)

include he in
theorem moduleEnd_idempotent : IsIdempotentElem (moduleEnd ρ e) :=
  mapped_idempotent (Representation.IntertwiningMap.equivAlgEnd ρ).toRingEquiv e he

/-- The endomorphisms over k[G] of the actual eV identify with the literal
corner of the original self-intertwiner ring. -/
def endRingEquiv : Module.End (MonoidAlgebra K G) (Range ρ e) ≃+* he.Corner :=
  (IdempotentEndomorphismCornerR2.ringEquiv (moduleEnd ρ e) (moduleEnd_idempotent ρ e he)).trans
    (cornerCongr (Representation.IntertwiningMap.equivAlgEnd ρ).toRingEquiv e he).symm

end Representation
end Feit.RepresentationIdempotentCornerR2
