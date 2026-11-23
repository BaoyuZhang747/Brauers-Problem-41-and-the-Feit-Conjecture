import Feit.EvenDTrialityCommonFibreR43

/-! The original one-graph actor sits in the common triality fibre without
changing the upper normal group or its quotient. Restrict only the original
lower subgroup to the quotient preimage. This is the exact coordinate join
needed to use the existing R41 constructed scheme action on that preimage.
No geometric action, cohomological comparison or character is postulated by
the equivalence. Those original inputs remain separate obligations. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalFibreRestrictionR43
open VirtualDiagonalCentralizer EvenDTrialityCommonFibreR43

variable {A : Type} [Group A] (N H : Subgroup A) [N.Normal]
  (K : Subgroup (A ⧸ N))

def lowerActor : Subgroup A := H ⊓ K.comap (quotientProjection N)

/-- The lower normal group is the very same original intersection. -/
def lowerNormalEquiv : N.subgroupOf (lowerActor N H K) ≃* N.subgroupOf H where
  toFun m := ⟨⟨m.val.val, m.val.property.1⟩, m.property⟩
  invFun m := ⟨⟨m.val.val, m.val.property, by
    change quotientProjection N m.val.val ∈ K
    have hm : quotientProjection N m.val.val = 1 :=
      (QuotientGroup.eq_one_iff _).mpr m.property
    rw [hm]
    exact K.one_mem⟩, m.property⟩
  left_inv m := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv m := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_mul' m n := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The full original fibre with restricted lower group is exactly the
preimage of K in the common fibre. The upper group remains A. -/
def fibreEquiv : Ambient N (lowerActor N H K) ≃* preimageActor N H K where
  toFun x := ⟨⟨(x.val.1, ⟨x.val.2.val, x.val.2.property.1⟩), x.property⟩, by
    change quotientProjection N x.val.1 ∈ K
    have hx : quotientProjection N x.val.1 = quotientProjection N x.val.2.val :=
      x.property
    rw [hx]
    exact x.val.2.property.2⟩
  invFun x := ⟨(x.val.val.1, ⟨x.val.val.2.val, x.val.val.2.property, by
    change quotientProjection N x.val.val.2.val ∈ K
    have hx : quotientProjection N x.val.val.1 = quotientProjection N x.val.val.2.val :=
      x.val.property
    rw [← hx]
    exact x.property⟩), x.val.property⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      rfl
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

variable [Finite A]

/-- Same n and m, with only the proved subtype coordinate change. -/
theorem normal_product (n : N) (m : N.subgroupOf H) :
    fibreEquiv N H K (normalProductInclusion N (lowerActor N H K)
      (n, (lowerNormalEquiv N H K).symm m)) =
    intoSubgroup N H (preimageActor N H K) (normal_le_preimageActor N H K) (n,m) := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

variable {T : Type*} [Monoid T]

/-- In particular T can be the automorphisms of the actual R41 skew Lang
scheme; this transports its constructed action, not an assumed coefficient. -/
def transportAction (act : Ambient N (lowerActor N H K) →* T) :
    preimageActor N H K →* T := act.comp (fibreEquiv N H K).symm.toMonoidHom

theorem normal_action (act : Ambient N (lowerActor N H K) →* T)
    (n : N) (m : N.subgroupOf H) :
    transportAction N H K act
      (intoSubgroup N H (preimageActor N H K) (normal_le_preimageActor N H K) (n,m)) =
    act (normalProductInclusion N (lowerActor N H K)
      (n, (lowerNormalEquiv N H K).symm m)) := by
  rw [← normal_product N H K n m]
  exact congrArg act ((fibreEquiv N H K).symm_apply_apply _)

end Feit.EvenDOriginalFibreRestrictionR43
