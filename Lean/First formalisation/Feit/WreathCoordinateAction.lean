import Feit.WreathNormalization
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Actual coordinate actions and the normalization change of coordinates. -/
noncomputable section
namespace Feit.PermutationWreathProduct

variable {T I G N : Type*} [Group T] [Group G] [Group N]

/-- Apply the component at the old coordinate, then move it to its new coordinate. -/
def coordinateAction (w : PermutationWreathProduct (MulAut T)
    (MonoidHom.id (Equiv.Perm I))) : MulAut (I → T) where
  toFun x j := w.left (w.right.symm j) (x (w.right.symm j))
  invFun y i := (w.left i).symm (y (w.right i))
  left_inv x := by funext i; simp
  right_inv y := by funext j; simp
  map_mul' x y := by funext j; simp

@[simp] theorem coordinateAction_coordinate
    (w : PermutationWreathProduct (MulAut T) (MonoidHom.id (Equiv.Perm I)))
    (x : I → T) (i : I) :
    coordinateAction w x (w.right i) = w.left i (x i) := by
  simp [coordinateAction]

/-- The concrete coordinate action respects the actual wreath multiplication. -/
def coordinateActionHom : PermutationWreathProduct (MulAut T)
    (MonoidHom.id (Equiv.Perm I)) →* MulAut (I → T) where
  toFun := coordinateAction
  map_one' := by
    apply MulEquiv.ext
    intro x
    funext i
    rfl
  map_mul' w v := by
    apply MulEquiv.ext
    intro x
    funext j
    obtain ⟨i, rfl⟩ := (w * v).right.surjective j
    change coordinateAction (w * v) x ((w * v).right i) =
      coordinateAction w (coordinateAction v x) (w.right (v.right i))
    simp only [coordinateAction_coordinate, mul_left, MonoidHom.id_apply, MulAut.mul_apply]

/-- The chosen component identifications, directed from new to old coordinates. -/
def coordinateChange (u : I → MulAut T) : MulAut (I → T) where
  toFun x i := u i (x i)
  invFun x i := (u i).symm (x i)
  left_inv x := by funext i; exact (u i).left_inv (x i)
  right_inv x := by funext i; exact (u i).right_inv (x i)
  map_mul' x y := by funext i; exact (u i).map_mul (x i) (y i)

@[simp] theorem coordinateChange_apply (u : I → MulAut T) (x : I → T) (i : I) :
    coordinateChange u x i = u i (x i) := rfl

@[simp] theorem coordinateChange_symm_apply (u : I → MulAut T) (x : I → T) (i : I) :
    (coordinateChange u).symm x i = (u i).symm (x i) := rfl

@[simp] theorem coordinateActionHom_base (u : I → MulAut T) :
    coordinateActionHom (baseEmbedding u) = coordinateChange u := rfl

/-- Wreath normalization is literally conjugation of the coordinate action. -/
theorem coordinateAction_normalized
    (w : G →* PermutationWreathProduct (MulAut T) (MonoidHom.id (Equiv.Perm I)))
    (u : I → MulAut T) (g : G) :
    coordinateAction (normalizedHom w u g) =
      (coordinateChange u)⁻¹ * coordinateAction (w g) * coordinateChange u := by
  change coordinateActionHom
    ((baseEmbedding u)⁻¹ * w g * ((baseEmbedding u)⁻¹)⁻¹) = _
  simp only [map_mul, map_inv, coordinateActionHom_base, inv_inv]
  rfl

/-- The same surjective cover expressed in the new coordinates. -/
def normalizedCover (F : (I → T) →* N) (u : I → MulAut T) : (I → T) →* N :=
  F.comp (coordinateChange u).toMonoidHom

@[simp] theorem normalizedCover_apply (F : (I → T) →* N) (u : I → MulAut T) (x : I → T) :
    normalizedCover F u x = F (coordinateChange u x) := rfl

theorem normalizedCover_surjective (F : (I → T) →* N) (hF : Function.Surjective F)
    (u : I → MulAut T) : Function.Surjective (normalizedCover F u) :=
  hF.comp (coordinateChange u).surjective

theorem normalizedCover_kernel (F : (I → T) →* N) (u : I → MulAut T) :
    (normalizedCover F u).ker = F.ker.comap (coordinateChange u).toMonoidHom := rfl

theorem normalizedCover_kernel_central (F : (I → T) →* N)
    (hc : F.ker ≤ Subgroup.center (I → T)) (u : I → MulAut T) :
    (normalizedCover F u).ker ≤ Subgroup.center (I → T) := by
  intro x hx
  have hz : coordinateChange u x ∈ Subgroup.center (I → T) := hc hx
  have hz' := (Subgroup.centerCongr (coordinateChange u).symm ⟨_, hz⟩).property
  change (coordinateChange u).symm (coordinateChange u x) ∈ Subgroup.center (I → T) at hz'
  simpa only [MulEquiv.symm_apply_apply] using hz'

/-- No new group identification is assumed: this is the first isomorphism theorem. -/
def normalizedQuotientEquiv (F : (I → T) →* N) (hF : Function.Surjective F)
    (u : I → MulAut T) : (I → T) ⧸ (normalizedCover F u).ker ≃* N :=
  QuotientGroup.quotientKerEquivOfSurjective _ (normalizedCover_surjective F hF u)

@[simp] theorem normalizedQuotientEquiv_mk (F : (I → T) →* N)
    (hF : Function.Surjective F) (u : I → MulAut T) (x : I → T) :
    normalizedQuotientEquiv F hF u (QuotientGroup.mk' (normalizedCover F u).ker x) =
      F (coordinateChange u x) := rfl

variable (F : (I → T) →* N) (hF : Function.Surjective F)
  (w : G →* PermutationWreathProduct (MulAut T) (MonoidHom.id (Equiv.Perm I)))
  (r : G →* MulAut N)
  (hact : ∀ g x, F (coordinateAction (w g) x) = r g (F x)) (u : I → MulAut T)

include hact in
/-- The normalized cover is equivariant for the original action on N. -/
theorem normalizedCover_equivariant (g : G) (x : I → T) :
    normalizedCover F u (coordinateAction (normalizedHom w u g) x) =
      r g (normalizedCover F u x) := by
  rw [normalizedCover_apply, coordinateAction_normalized]
  change F (coordinateChange u ((coordinateChange u).symm
    (coordinateAction (w g) (coordinateChange u x)))) = _
  rw [MulEquiv.apply_symm_apply]
  exact hact g (coordinateChange u x)

include hact in
/-- Preservation of the new kernel is derived from cover equivariance. -/
theorem normalizedCover_kernel_preserved (g : G) (x : I → T)
    (hx : x ∈ (normalizedCover F u).ker) :
    coordinateAction (normalizedHom w u g) x ∈ (normalizedCover F u).ker := by
  change normalizedCover F u (coordinateAction (normalizedHom w u g) x) = 1
  rw [normalizedCover_equivariant F w r hact u]
  change normalizedCover F u x = 1 at hx
  rw [hx, map_one]

/-- The actual action on the quotient; the next theorem proves its lift formula. -/
def normalizedQuotientAction : G →* MulAut ((I → T) ⧸ (normalizedCover F u).ker) :=
  (MulAut.congr (normalizedQuotientEquiv F hF u).symm).toMonoidHom.comp r

include hact in
theorem normalizedQuotientAction_mk (g : G) (x : I → T) :
    normalizedQuotientAction F hF r u g (QuotientGroup.mk' (normalizedCover F u).ker x) =
      QuotientGroup.mk' (normalizedCover F u).ker (coordinateAction (normalizedHom w u g) x) := by
  apply (normalizedQuotientEquiv F hF u).injective
  change normalizedQuotientEquiv F hF u ((normalizedQuotientEquiv F hF u).symm
    (r g (normalizedQuotientEquiv F hF u (QuotientGroup.mk' (normalizedCover F u).ker x)))) = _
  rw [MulEquiv.apply_symm_apply, normalizedQuotientEquiv_mk, normalizedQuotientEquiv_mk]
  exact (normalizedCover_equivariant F w r hact u g x).symm

@[simp] theorem normalizedQuotientAction_congr (g : G) :
    MulAut.congr (normalizedQuotientEquiv F hF u) (normalizedQuotientAction F hF r u g) = r g := by
  apply MulEquiv.ext
  intro n
  change normalizedQuotientEquiv F hF u ((normalizedQuotientEquiv F hF u).symm
    (r g (normalizedQuotientEquiv F hF u ((normalizedQuotientEquiv F hF u).symm n)))) = _
  simp only [MulEquiv.apply_symm_apply]

/-- Conjugating the complete quotient action image recovers exactly the original action image. -/
theorem normalizedQuotientAction_range :
    (normalizedQuotientAction F hF r u).range.map
      (MulAut.congr (normalizedQuotientEquiv F hF u)).toMonoidHom = r.range := by
  rw [← MonoidHom.range_comp]
  congr 1
  apply MonoidHom.ext
  intro g
  exact normalizedQuotientAction_congr F hF r u g

end Feit.PermutationWreathProduct
