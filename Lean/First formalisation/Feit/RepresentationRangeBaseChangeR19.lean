import Feit.RepresentationRangeCarrierR14
import Feit.IntegralRepresentationScalarExtension

/-! Scalar extension of an actual idempotent range. Tensoring the split
inclusion and projection gives an explicit inverse, without finite dimension,
irreducibility or a flatness assumption. The final equivalence uses the
existing group-algebra range carrier and preserves its ambient vector value. -/
noncomputable section
open scoped TensorProduct
namespace Feit.RepresentationRangeBaseChangeR19

section Linear
variable {K L V W : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
  (e : Module.End K V) (he : IsIdempotentElem e)
  (f : Module.End L W) (hf : IsIdempotentElem f)
  (F : L ⊗[K] V ≃ₗ[L] W)
  (hmap : F.conj (e.baseChange L) = f)

def tensorInclusion : L ⊗[K] LinearMap.range e →ₗ[L] L ⊗[K] V :=
  (LinearMap.range e).subtype.baseChange L

def tensorProjection : L ⊗[K] V →ₗ[L] L ⊗[K] LinearMap.range e :=
  e.rangeRestrict.baseChange L

include he in
theorem projection_inclusion (x : L ⊗[K] LinearMap.range e) :
    tensorProjection e (tensorInclusion e x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul a x =>
    change a ⊗ₜ[K] e.rangeRestrict x.val = a ⊗ₜ[K] x
    congr 1
    exact Subtype.ext (IdempotentEndomorphismCornerR2.apply_range e he x)

theorem inclusion_projection (x : L ⊗[K] V) :
    tensorInclusion e (tensorProjection e x) = e.baseChange L x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul a x => rfl

include he in
theorem inclusion_fixed (x : L ⊗[K] LinearMap.range e) :
    e.baseChange L (tensorInclusion e x) = tensorInclusion e x := by
  rw [← inclusion_projection, projection_inclusion e he]

include hmap in
theorem conjugation_apply (x : L ⊗[K] V) :
    F (e.baseChange L x) = f (F x) := by
  have h := LinearMap.congr_fun hmap (F x)
  simpa only [LinearEquiv.conj_apply_apply, F.symm_apply_apply] using h

def rangeMap : L ⊗[K] LinearMap.range e →ₗ[L] LinearMap.range f :=
  (F.toLinearMap.comp (tensorInclusion e)).codRestrict _ (by
    intro x
    refine ⟨F (tensorInclusion e x), ?_⟩
    change f (F (tensorInclusion e x)) = F (tensorInclusion e x)
    rw [← conjugation_apply e f F hmap, inclusion_fixed e he])

def rangeLinearEquiv : L ⊗[K] LinearMap.range e ≃ₗ[L] LinearMap.range f where
  __ := rangeMap e he f F hmap
  invFun y := tensorProjection e (F.symm y.val)
  left_inv x := by
    change tensorProjection e (F.symm (F (tensorInclusion e x))) = x
    rw [F.symm_apply_apply]
    exact projection_inclusion e he x
  right_inv y := by
    apply Subtype.ext
    change F (tensorInclusion e (tensorProjection e (F.symm y.val))) = y.val
    rw [inclusion_projection, conjugation_apply e f F hmap, F.apply_symm_apply]
    exact IdempotentEndomorphismCornerR2.apply_range f hf y

theorem rangeLinearEquiv_tmul (a : L) (x : LinearMap.range e) :
    (rangeLinearEquiv e he f hf F hmap (a ⊗ₜ[K] x) : W) =
      F (a ⊗ₜ[K] (x : V)) := rfl
end Linear

section Representation
open RepresentationIdempotentCornerR2 RepresentationRangeCarrierR14

variable {K L G V W : Type*} [Field K] [Field L] [Algebra K L] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
  (rho : Representation K G V) (sigma : Representation L G W)
  (E : Representation.Equiv (IntegralReduction.baseChange (k := L) rho) sigma)
  (e : Representation.IntertwiningMap rho rho) (he : IsIdempotentElem e)
  (f : Representation.IntertwiningMap sigma sigma) (hf : IsIdempotentElem f)
  (hmap : E.toLinearEquiv.conj (e.toLinearMap.baseChange L) = f.toLinearMap)

include he in
theorem linear_idempotent : IsIdempotentElem e.toLinearMap := by
  change e.toLinearMap * e.toLinearMap = e.toLinearMap
  exact congrArg (fun z : Representation.IntertwiningMap rho rho => z.toLinearMap) he.eq

def literalEquiv :
    Representation.Equiv
      (IntegralReduction.baseChange (k := L) e.range.toRepresentation)
      f.range.toRepresentation where
  __ := rangeLinearEquiv e.toLinearMap (linear_idempotent rho e he)
    f.toLinearMap (linear_idempotent sigma f hf) E.toLinearEquiv hmap
  isIntertwining' g := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
    | tmul a x =>
      apply Subtype.ext
      change E.toLinearEquiv (a ⊗ₜ[K] rho g (x : V)) =
        sigma g (E.toLinearEquiv (a ⊗ₜ[K] (x : V)))
      exact LinearMap.congr_fun (E.isIntertwining' g) (a ⊗ₜ[K] (x : V))

theorem literalEquiv_tmul (a : L) (x : LinearMap.range e.toLinearMap) :
    (literalEquiv rho sigma E e he f hf hmap (a ⊗ₜ[K] x) : W) =
      E (a ⊗ₜ[K] (x : V)) := rfl

def rangeEquiv :
    Representation.Equiv
      (IntegralReduction.baseChange (k := L) (rangeRepresentation rho e))
      (rangeRepresentation sigma f) :=
  ((IntegralReduction.baseChangeEquiv (F := L) (rangeRepresentationEquiv rho e)).trans
    (literalEquiv rho sigma E e he f hf hmap)).trans (rangeRepresentationEquiv sigma f).symm

theorem rangeEquiv_tmul (a : L) (x : Range rho e) :
    rangeEmbedding sigma f (rangeEquiv rho sigma E e he f hf hmap (a ⊗ₜ[K] x)) =
      E (a ⊗ₜ[K] rangeEmbedding rho e x) := by
  simp only [rangeEquiv, Representation.Equiv.trans_apply,
    IntegralReduction.baseChangeEquiv_tmul]
  change rangeEmbedding sigma f ((literalRangeEquiv sigma f).symm
    (literalEquiv rho sigma E e he f hf hmap
      (a ⊗ₜ[K] rangeRepresentationEquiv rho e x))) = _
  exact (literalRangeEquiv_symm_apply sigma f
    (literalEquiv rho sigma E e he f hf hmap
      (a ⊗ₜ[K] rangeRepresentationEquiv rho e x))).trans rfl
end Representation

end Feit.RepresentationRangeBaseChangeR19
