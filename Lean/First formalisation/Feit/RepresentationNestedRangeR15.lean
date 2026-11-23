import Feit.RepresentationLiteralRangeCornerR14

/-! The range of an original corner operator inside the selected range is
the SAME range in the original representation. The equivalence is constructed
by double inclusion, not assumed. No centrality, primitivity, dimension or
irreducibility of the ambient representation is required. -/

noncomputable section
namespace Feit.RepresentationNestedRangeR15

open RepresentationLiteralRangeCornerR14

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V) (E F : Representation.IntertwiningMap ρ ρ)
  (hE : IsIdempotentElem E) (hEF : E * F = F) (hFE : F * E = F)

/-- Restrict the actual original corner operator to the selected range. -/
def localOperator : Representation.IntertwiningMap E.range.toRepresentation
    E.range.toRepresentation :=
  (cornerEquiv ρ E hE).symm
    ⟨F, (Subsemigroup.mem_corner_iff hE).mpr ⟨hEF, hFE⟩⟩

theorem localOperator_apply (x : LinearMap.range E.toLinearMap) :
    (localOperator ρ E F hE hEF hFE x : V) = F (x : V) :=
  cornerEquiv_symm_apply ρ E hE _ x

/-- Double inclusion is an actual intertwiner into the original range. -/
def inclusion : Representation.IntertwiningMap
    (localOperator ρ E F hE hEF hFE).range.toRepresentation
    F.range.toRepresentation where
  toLinearMap :=
    { toFun := fun x => ⟨((x.val : LinearMap.range E.toLinearMap) : V), by
        obtain ⟨y, hy⟩ := x.property
        refine ⟨(y : V), ?_⟩
        have hv := congrArg (fun z : LinearMap.range E.toLinearMap => (z : V)) hy
        exact (localOperator_apply ρ E F hE hEF hFE y).symm.trans hv⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

theorem inclusion_apply
    (x : LinearMap.range (localOperator ρ E F hE hEF hFE).toLinearMap) :
    (inclusion ρ E F hE hEF hFE x : V) =
      ((x.val : LinearMap.range E.toLinearMap) : V) := rfl

/-- Every original image F(v) is already obtained inside E(V), because FE=F. -/
theorem inclusion_bijective : Function.Bijective (inclusion ρ E F hE hEF hFE) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : LinearMap.range F.toLinearMap => (z : V)) h
  · intro y
    obtain ⟨v, hv⟩ := y.property
    let x : LinearMap.range E.toLinearMap := ⟨E v, v, rfl⟩
    let z : LinearMap.range (localOperator ρ E F hE hEF hFE).toLinearMap :=
      ⟨localOperator ρ E F hE hEF hFE x, x, rfl⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext
    change (localOperator ρ E F hE hEF hFE x : V) = (y : V)
    have hfv : F (E v) = F v :=
      congrArg (fun t : Representation.IntertwiningMap ρ ρ => t v) hFE
    exact (localOperator_apply ρ E F hE hEF hFE x).trans (hfv.trans hv)

/-- The actual nested and original ranges carry the same group representation. -/
def rangeEquiv : Representation.Equiv
    (localOperator ρ E F hE hEF hFE).range.toRepresentation
    F.range.toRepresentation :=
  (inclusion ρ E F hE hEF hFE).ofBijective (inclusion_bijective ρ E F hE hEF hFE)

theorem rangeEquiv_apply
    (x : LinearMap.range (localOperator ρ E F hE hEF hFE).toLinearMap) :
    (rangeEquiv ρ E F hE hEF hFE x : V) =
      ((x.val : LinearMap.range E.toLinearMap) : V) := rfl

theorem rangeEquiv_symm_apply (y : LinearMap.range F.toLinearMap) :
    (((rangeEquiv ρ E F hE hEF hFE).symm y).val : V) = (y : V) := by
  have h := rangeEquiv_apply ρ E F hE hEF hFE ((rangeEquiv ρ E F hE hEF hFE).symm y)
  exact h.symm.trans (congrArg (fun z : LinearMap.range F.toLinearMap => (z : V))
    ((rangeEquiv ρ E F hE hEF hFE).apply_symm_apply y))

end Feit.RepresentationNestedRangeR15
