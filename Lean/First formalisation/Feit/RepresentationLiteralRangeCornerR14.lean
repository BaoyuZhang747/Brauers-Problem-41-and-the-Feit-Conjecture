import Feit.RepresentationRangeCarrierR14

/-! The full self-intertwiner ring of the literal original range is the
original idempotent corner. The existing group-algebra corner theorem supplies
the equivalence; the formulas retain its actual restriction and extension.
No centrality, primitivity, ambient dimension, or irreducibility is assumed. -/

noncomputable section
namespace Feit.RepresentationLiteralRangeCornerR14

open RepresentationIdempotentCornerR2 RepresentationRangeCarrierR14

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V) (e : Representation.IntertwiningMap ρ ρ)

/-- The literal restricted representation has the same group-algebra module
as the original range used by the corner theorem. -/
def moduleRangeEquiv : e.range.toRepresentation.asModule ≃ₗ[MonoidAlgebra K G] Range ρ e :=
  let q := rangeRepresentationEquiv ρ e
  let f : e.range.toRepresentation.asModule ≃ₗ[MonoidAlgebra K G]
      (rangeRepresentation ρ e).asModule :=
    { toLinearMap := Representation.IntertwiningMap.equivLinearMapAsModule
        e.range.toRepresentation (rangeRepresentation ρ e) q.symm.toIntertwiningMap
      invFun := q
      left_inv := q.right_inv
      right_inv := q.left_inv }
  f.trans (GroupAlgebraRepresentation.moduleEquiv
    (K := K) (G := G) (M := Range ρ e))

variable (he : IsIdempotentElem e)

/-- The whole original corner, not an assumed restricted commutant. -/
def cornerEquiv : Representation.IntertwiningMap e.range.toRepresentation
    e.range.toRepresentation ≃+* he.Corner :=
  (Representation.IntertwiningMap.equivAlgEnd e.range.toRepresentation).toRingEquiv.trans
    ((moduleRangeEquiv ρ e).conjRingEquiv.trans (endRingEquiv ρ e he))

/-- Restrict a corner operator by its original action on each vector. -/
theorem cornerEquiv_symm_apply (z : he.Corner) (x : LinearMap.range e.toLinearMap) :
    ((cornerEquiv ρ e he).symm z x : V) = z.val (x : V) := by
  change (literalRangeEquiv ρ e
    ((endRingEquiv ρ e he).symm z ((literalRangeEquiv ρ e).symm x)) : V) = _
  rw [literalRangeEquiv_apply]
  change z.val (rangeEmbedding ρ e ((literalRangeEquiv ρ e).symm x)) = _
  rw [literalRangeEquiv_symm_apply]

/-- Extension is the same original projection, range operator, and inclusion. -/
theorem cornerEquiv_apply
    (f : Representation.IntertwiningMap e.range.toRepresentation e.range.toRepresentation)
    (v : V) :
    (cornerEquiv ρ e he f).val v =
      (f (⟨e v, v, rfl⟩ : LinearMap.range e.toLinearMap) : V) := by
  let x : LinearMap.range e.toLinearMap := ⟨e v, v, rfl⟩
  have h := cornerEquiv_symm_apply ρ e he (cornerEquiv ρ e he f) x
  rw [RingEquiv.symm_apply_apply] at h
  have hz := ((Subsemigroup.mem_corner_iff he).mp (cornerEquiv ρ e he f).property).2
  have hv := congrArg (fun t : Representation.IntertwiningMap ρ ρ => t v) hz
  change (cornerEquiv ρ e he f).val (e v) = (cornerEquiv ρ e he f).val v at hv
  exact hv.symm.trans h.symm

/-- The original scalar multiple of the block identity as a literal corner element. -/
def scalarCorner (a : K) : he.Corner :=
  ⟨a • e, (Subsemigroup.mem_corner_iff he).mpr ⟨by
    rw [mul_smul_comm, he.eq], by rw [smul_mul_assoc, he.eq]⟩⟩

/-- A scalar multiple of the original idempotent is the same scalar on its range. -/
theorem cornerEquiv_symm_scalar (a : K) :
    (cornerEquiv ρ e he).symm (scalarCorner (ρ := ρ) (e := e) (he := he) a) =
      a • (1 : Representation.IntertwiningMap e.range.toRepresentation
        e.range.toRepresentation) := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((cornerEquiv ρ e he).symm
    (scalarCorner (ρ := ρ) (e := e) (he := he) a) x : V) = a • (x : V)
  have hval := cornerEquiv_symm_apply ρ e he
    (scalarCorner (ρ := ρ) (e := e) (he := he) a)
    (show LinearMap.range e.toLinearMap from x)
  refine hval.trans ?_
  change a • e (x : V) = a • (x : V)
  obtain ⟨v, hv⟩ := x.property
  rw [← hv]
  exact congrArg (fun w : V => a • w)
    (congrArg (fun t : Representation.IntertwiningMap ρ ρ => t v) he.eq)

end Feit.RepresentationLiteralRangeCornerR14
