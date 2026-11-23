import Feit.CentralCocycleFiberMap

/-! Exact normal-intersection coordinates for representations on the common cover. -/

noncomputable section
namespace Feit.CentralCocycleExtension
variable {A Z : Type*} [Group A] [CommGroup Z] (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z) (H : Subgroup A)

/-- The cover intersection is the original M = N intersection H, with its original coordinates. -/
def intersectionEquiv : (normal N α).subgroupOf (lower N α H) ≃* N.subgroupOf H where
  toFun x := ⟨⟨x.val.val.base, x.val.property⟩, normal_le_preimage N α x.property⟩
  invFun m := ⟨⟨normalInclusion N α ⟨m.val, m.property⟩, m.val.property⟩,
    ⟨⟨m.val, m.property⟩, rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Extension.ext
    · change 1 = x.val.val.scalar
      obtain ⟨n, hn⟩ := x.property
      have he := congrArg Extension.scalar hn
      exact he
    · rfl
  right_inv m := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_mul' _ _ := rfl

@[simp] theorem intersectionEquiv_base (x : (normal N α).subgroupOf (lower N α H)) :
    ((intersectionEquiv N α H x : H) : A) = x.val.val.base := rfl

@[simp] theorem intersectionEquiv_symm_val (m : N.subgroupOf H) :
    (((intersectionEquiv N α H).symm m : lower N α H) : Extension N α) =
      normalInclusion N α ⟨m.val, m.property⟩ := rfl

/-- The actual inclusion of the original M into the lower cover. -/
def lowerNormalInclusion : N.subgroupOf H →* lower N α H :=
  ((normal N α).subgroupOf (lower N α H)).subtype.comp
    (intersectionEquiv N α H).symm.toMonoidHom

@[simp] theorem lowerNormalInclusion_val (m : N.subgroupOf H) :
    (lowerNormalInclusion N α H m : Extension N α) =
      normalInclusion N α ⟨m.val, m.property⟩ := rfl

@[simp] theorem lowerProjection_normal (m : N.subgroupOf H) :
    lowerProjection N α H (lowerNormalInclusion N α H m) = (m : H) := rfl

@[simp] theorem normalEquiv_symm_base (n : normal N α) :
    ((normalEquiv N α).symm n : A) = n.val.base := by
  have he := congrArg (fun x : normal N α => (x : Extension N α).base)
    ((normalEquiv N α).apply_symm_apply n)
  exact he

end Feit.CentralCocycleExtension
