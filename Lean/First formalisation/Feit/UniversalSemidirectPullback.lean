import Feit.UniversalCoverActions
import Feit.OuterActions
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Index

/-!
# The actual semidirect group in universal-cover pullback

This constructs the group and proves its full centralizer and induced-action
statements in round08 `elem:universal-pullback`. The cover is supplied by its
literal universal property; no existence of a universal cover is asserted.
-/

noncomputable section
namespace Feit.UniversalSemidirectPullback

universe u
variable {E U : Type u} [Group E] [Group U]
variable (N : Subgroup E) [N.Normal] (C : UniversalPerfectCentralCover U N)

/-- Lift the actual ambient conjugation action uniquely through the cover. -/
def liftedAction : E →* MulAut U :=
  C.automorphismLift.comp (conjugationAction N)

abbrev Ambient := U ⋊[liftedAction N C] E

instance [Finite U] [Finite E] : Finite (Ambient N C) :=
  Finite.of_equiv (U × E) SemidirectProduct.equivProd.symm

/-- The source map `(u,e) ↦ π(u)e`. -/
def projection : Ambient N C →* E :=
  SemidirectProduct.lift (N.subtype.comp C.projection) (MonoidHom.id E) (by
    intro e
    ext t
    exact congrArg Subtype.val (C.automorphismLift_projection (conjugationAction N e) t))

@[simp] theorem projection_apply (x : Ambient N C) :
    projection N C x = (C.projection x.left : E) * x.right := rfl

@[simp] theorem projection_inl (t : U) :
    projection N C (SemidirectProduct.inl t) = (C.projection t : E) := by
  simp [projection]

@[simp] theorem projection_inr (e : E) :
    projection N C (SemidirectProduct.inr e) = e := by simp [projection]

theorem projection_surjective : Function.Surjective (projection N C) :=
  fun e => ⟨SemidirectProduct.inr e, projection_inr N C e⟩

/-- The literal embedded universal cover. -/
def normalSubgroup : Subgroup (Ambient N C) := SemidirectProduct.inl.range

instance normalSubgroup_normal : (normalSubgroup N C).Normal := by
  change (SemidirectProduct.inl : U →* Ambient N C).range.Normal
  rw [SemidirectProduct.range_inl_eq_ker_rightHom]
  infer_instance

def normalEquiv : U ≃* normalSubgroup N C where
  toFun t := ⟨SemidirectProduct.inl t, ⟨t, rfl⟩⟩
  invFun t := (t : Ambient N C).left
  left_inv _ := rfl
  right_inv t := by
    obtain ⟨x, hx⟩ := t.property
    apply Subtype.ext
    change SemidirectProduct.inl (t : Ambient N C).left = (t : Ambient N C)
    rw [← hx]
    rfl
  map_mul' _ _ := by
    apply Subtype.ext
    exact map_mul SemidirectProduct.inl _ _

@[simp] theorem normalEquiv_coe (t : U) :
    (normalEquiv N C t : Ambient N C) = SemidirectProduct.inl t := rfl

/-- The cover projection on the literally embedded normal group. -/
def normalProjection : normalSubgroup N C →* N :=
  C.projection.comp (normalEquiv N C).symm.toMonoidHom

@[simp] theorem normalProjection_normalEquiv (t : U) :
    normalProjection N C (normalEquiv N C t) = C.projection t := by
  simp [normalProjection]

theorem normalProjection_surjective : Function.Surjective (normalProjection N C) :=
  C.surjective.comp (normalEquiv N C).symm.surjective

theorem normalProjection_coe (t : normalSubgroup N C) :
    (normalProjection N C t : E) = projection N C t := by
  obtain ⟨u, rfl⟩ := (normalEquiv N C).surjective t
  simp

theorem normalSubgroup_map : (normalSubgroup N C).map (projection N C) = N := by
  ext e
  constructor
  · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
    simp
  · intro he
    obtain ⟨t, ht⟩ := C.surjective ⟨e, he⟩
    refine ⟨SemidirectProduct.inl t, ⟨t, rfl⟩, ?_⟩
    simpa using congrArg Subtype.val ht

/-- The source's inverse-image supplement. -/
def lowerSubgroup (H : Subgroup E) : Subgroup (Ambient N C) :=
  H.comap (projection N C)

theorem lowerSubgroup_comap_inl (H : Subgroup E) :
    (lowerSubgroup N C H).comap SemidirectProduct.inl =
      (H.subgroupOf N).comap C.projection := by
  ext t
  change projection N C (SemidirectProduct.inl t) ∈ H ↔ (C.projection t : E) ∈ H
  rw [projection_inl]

theorem normal_intersection_index (H : Subgroup E) :
    (normalSubgroup N C ⊓ lowerSubgroup N C H).relIndex (normalSubgroup N C) =
      (N ⊓ H).relIndex N := by
  simp only [Subgroup.inf_relIndex_left]
  change (H.comap (projection N C)).relIndex (normalSubgroup N C) = H.relIndex N
  rw [Subgroup.relIndex_comap, normalSubgroup_map]

/-- Conjugation by a semidirect element, expressed on the original cover. -/
def inducedAction : Ambient N C →* MulAut U :=
  C.automorphismLift.comp ((conjugationAction N).comp (projection N C))

theorem inducedAction_formula (x : Ambient N C) :
    inducedAction N C x = MulAut.conj x.left * liftedAction N C x.right := by
  change C.automorphismLift (conjugationAction N ((C.projection x.left : E) * x.right)) = _
  rw [map_mul, map_mul]
  congr 1
  have h : conjugationAction N (C.projection x.left : E) =
      MulAut.conj (C.projection x.left) := by
    ext t
    rfl
  rw [h]
  exact C.automorphismLift_conj x.left

theorem inl_inducedAction (x : Ambient N C) (t : U) :
    SemidirectProduct.inl (inducedAction N C x t) =
      x * SemidirectProduct.inl t * x⁻¹ := by
  rw [inducedAction_formula]
  apply SemidirectProduct.ext
  · simp [MulAut.mul_apply, MulAut.conj_apply, mul_assoc]
  · simp

/-- This is the actual conjugation action, transported across the embedding. -/
theorem conjugationAction_normalEquiv (x : Ambient N C) (t : U) :
    conjugationAction (normalSubgroup N C) x (normalEquiv N C t) =
      normalEquiv N C (inducedAction N C x t) := by
  apply Subtype.ext
  exact (inl_inducedAction N C x t).symm

theorem inducedAction_ker : (inducedAction N C).ker =
    Subgroup.centralizer (normalSubgroup N C) := by
  ext x
  constructor
  · intro hx y hy
    obtain ⟨t, rfl⟩ := hy
    have h := inl_inducedAction N C x t
    rw [show inducedAction N C x = 1 from hx] at h
    simpa using (mul_inv_eq_iff_eq_mul.mp h.symm).symm
  · intro hx
    apply MulEquiv.ext
    intro t
    apply SemidirectProduct.inl_injective (φ := liftedAction N C)
    rw [inl_inducedAction]
    change x * SemidirectProduct.inl t * x⁻¹ = SemidirectProduct.inl t
    rw [← hx _ ⟨t, rfl⟩, mul_inv_cancel_right]

/-- There are no extra centralizing automorphisms above the central cover. -/
theorem centralizer_eq : Subgroup.centralizer (normalSubgroup N C) =
    (Subgroup.centralizer N).comap (projection N C) := by
  rw [← inducedAction_ker, ← conjugationAction_ker]
  ext x
  change C.automorphismLift (conjugationAction N (projection N C x)) = 1 ↔
    conjugationAction N (projection N C x) = 1
  exact map_eq_one_iff C.automorphismLift C.automorphismLift_injective

theorem kernel_le_centralizer : (projection N C).ker ≤
    Subgroup.centralizer (normalSubgroup N C) := by
  rw [centralizer_eq]
  intro x hx
  change projection N C x ∈ Subgroup.centralizer N
  rw [show projection N C x = 1 from hx]
  exact (Subgroup.centralizer (N : Set E)).one_mem

theorem mem_projection_kernel_iff (x : Ambient N C) :
    x ∈ (projection N C).ker ↔ x.right = (C.projection x.left : E)⁻¹ := by
  change (C.projection x.left : E) * x.right = 1 ↔ _
  exact mul_eq_one_iff_eq_inv'

/-- The induced automorphisms are exactly the unique lifts of the old image. -/
theorem inducedAction_range : (inducedAction N C).range =
    (conjugationImage N).map C.automorphismLift := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨conjugationAction N (projection N C x), ⟨projection N C x, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨e, rfl⟩, rfl⟩
    exact ⟨SemidirectProduct.inr e, by simp [inducedAction]⟩

theorem transported_conjugationAction :
    (MulAut.congr (normalEquiv N C).symm).toMonoidHom.comp
      (conjugationAction (normalSubgroup N C)) = inducedAction N C := by
  ext x t
  change (normalEquiv N C).symm
    (conjugationAction (normalSubgroup N C) x (normalEquiv N C t)) = _
  rw [conjugationAction_normalEquiv]
  exact (normalEquiv N C).symm_apply_apply _

/-- Literal action-image statement, identifying the embedded normal group
with the universal cover by its actual group isomorphism. -/
theorem conjugationImage_transport :
    (conjugationImage (normalSubgroup N C)).map
      (MulAut.congr (normalEquiv N C).symm).toMonoidHom =
      (conjugationImage N).map C.automorphismLift := by
  rw [conjugationImage, MonoidHom.map_range, transported_conjugationAction,
    inducedAction_range]

end Feit.UniversalSemidirectPullback
