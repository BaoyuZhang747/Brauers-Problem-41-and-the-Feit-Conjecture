import Feit.OuterActions
import Mathlib.GroupTheory.SemidirectProduct

/-! The actual semidirect action map in manuscript cla:central-inflation.
The full centralizer is its kernel, without a centreless or perfect hypothesis. -/
noncomputable section
namespace Feit.CentralInflationGeometryR11

variable {N : Type*} [Group N] (A : Subgroup (MulAut N))
  (hA : ∀ n : N, MulAut.conj n ∈ A)

def innerMap : N →* A := (MulAut.conj : N →* MulAut N).codRestrict A hA

@[simp] theorem innerMap_coe (n : N) :
    (innerMap A hA n : MulAut N) = MulAut.conj n := rfl

def innerSubgroup : Subgroup A := (innerMap A hA).range

abbrev Ambient := N ⋊[A.subtype] A

instance [Finite N] [Finite A] : Finite (Ambient A) :=
  Finite.of_equiv (N × A) SemidirectProduct.equivProd.symm

def projection : Ambient A →* A :=
  SemidirectProduct.lift (innerMap A hA) (MonoidHom.id A) (by
    intro a
    apply MonoidHom.ext
    intro n
    apply Subtype.ext
    apply MulEquiv.ext
    intro t
    simp [innerMap, MulAut.conj_apply, mul_assoc])

@[simp] theorem projection_apply (x : Ambient A) :
    projection A hA x = innerMap A hA x.left * x.right := rfl

@[simp] theorem projection_inl (n : N) :
    projection A hA (SemidirectProduct.inl n) = innerMap A hA n := by
  simp [projection]

@[simp] theorem projection_inr (a : A) :
    projection A hA (SemidirectProduct.inr a) = a := by simp [projection]

theorem projection_surjective : Function.Surjective (projection A hA) :=
  fun a => ⟨SemidirectProduct.inr a, projection_inr A hA a⟩

def normal : Subgroup (Ambient A) := SemidirectProduct.inl.range

instance normal_normal : (normal A).Normal := by
  change (SemidirectProduct.inl : N →* Ambient A).range.Normal
  rw [SemidirectProduct.range_inl_eq_ker_rightHom]
  infer_instance

def normalEquiv : N ≃* normal A where
  toFun n := ⟨SemidirectProduct.inl n, ⟨n, rfl⟩⟩
  invFun n := (n : Ambient A).left
  left_inv _ := rfl
  right_inv n := by
    obtain ⟨t, ht⟩ := n.property
    apply Subtype.ext
    change SemidirectProduct.inl (n : Ambient A).left = (n : Ambient A)
    rw [← ht]
    rfl
  map_mul' _ _ := by
    apply Subtype.ext
    exact map_mul SemidirectProduct.inl _ _

@[simp] theorem normalEquiv_coe (n : N) :
    (normalEquiv A n : Ambient A) = SemidirectProduct.inl n := rfl

def normalProjection : normal A →* innerSubgroup A hA :=
  (innerMap A hA).rangeRestrict.comp (normalEquiv A).symm.toMonoidHom

theorem normalProjection_surjective : Function.Surjective (normalProjection A hA) :=
  (innerMap A hA).rangeRestrict_surjective.comp (normalEquiv A).symm.surjective

@[simp] theorem normalProjection_coe (n : normal A) :
    (normalProjection A hA n : A) = projection A hA n := by
  obtain ⟨t, rfl⟩ := (normalEquiv A).surjective n
  change innerMap A hA ((normalEquiv A).symm (normalEquiv A t)) =
    projection A hA (SemidirectProduct.inl t)
  rw [MulEquiv.symm_apply_apply, projection_inl]

theorem normal_map : (normal A).map (projection A hA) = innerSubgroup A hA := by
  change (SemidirectProduct.inl : N →* Ambient A).range.map (projection A hA) = _
  rw [MonoidHom.map_range]
  congr 1

theorem inl_projection (x : Ambient A) (n : N) :
    SemidirectProduct.inl ((projection A hA x : MulAut N) n) =
      x * SemidirectProduct.inl n * x⁻¹ := by
  apply SemidirectProduct.ext
  · simp [projection_apply, MulAut.mul_apply, MulAut.conj_apply, mul_assoc]
  · simp

theorem conjugationAction_normalEquiv (x : Ambient A) (n : N) :
    conjugationAction (normal A) x (normalEquiv A n) =
      normalEquiv A ((projection A hA x : MulAut N) n) := by
  apply Subtype.ext
  exact (inl_projection A hA x n).symm

theorem centralizer_eq : Subgroup.centralizer (normal A : Set (Ambient A)) =
    (projection A hA).ker := by
  ext x
  constructor
  · intro hx
    apply Subtype.ext
    apply MulEquiv.ext
    intro n
    apply SemidirectProduct.inl_injective (φ := A.subtype)
    rw [inl_projection]
    change x * SemidirectProduct.inl n * x⁻¹ = SemidirectProduct.inl n
    rw [← hx _ ⟨n, rfl⟩, mul_inv_cancel_right]
  · intro hx y hy
    obtain ⟨n, rfl⟩ := hy
    have h := inl_projection A hA x n
    rw [show projection A hA x = 1 from hx] at h
    simpa using (mul_inv_eq_iff_eq_mul.mp h.symm).symm

theorem transported_conjugationAction :
    (MulAut.congr (normalEquiv A).symm).toMonoidHom.comp
      (conjugationAction (normal A)) = A.subtype.comp (projection A hA) := by
  ext x n
  change (normalEquiv A).symm
    (conjugationAction (normal A) x (normalEquiv A n)) = _
  rw [conjugationAction_normalEquiv A hA x n]
  exact (normalEquiv A).symm_apply_apply _

include hA in
theorem conjugationImage_transport :
    (conjugationImage (normal A)).map
      (MulAut.congr (normalEquiv A).symm).toMonoidHom = A := by
  rw [conjugationImage, MonoidHom.map_range, transported_conjugationAction A hA]
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    exact (projection A hA x).property
  · intro ha
    obtain ⟨x, hx⟩ := projection_surjective A hA ⟨a, ha⟩
    exact ⟨x, congrArg Subtype.val hx⟩

end Feit.CentralInflationGeometryR11
