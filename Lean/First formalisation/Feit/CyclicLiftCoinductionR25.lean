import Feit.CyclicLiftCoinductionGeometryR25

/-! Restriction to the original normal group identifies the actual ambient
coinduced carrier with its parabolic coinduced carrier. The inverse and the
generator action are derived from the canonical cyclic-coordinate factor. -/
noncomputable section
namespace Feit.CyclicLiftCoinductionR25
open CyclicAutomorphismAmbient (Ambient generatorAut)
open CyclicLiftQuotientR14 (carrier generator)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftCoinductionGeometryR25

variable {S K V : Type*} [Group S] [Fintype S] [Field K]
  [AddCommGroup V] [Module K V]
  (phi : MulAut S) (P : Subgroup S) (hP : P.map phi.toMonoidHom = P)
  (X : Representation K (carrier phi P 1) V)

def restriction :
    Representation.coindV (carrier phi P 1).subtype X →ₗ[K]
      Representation.coindV P.subtype (X.comp (lowerHom phi P 1)) where
  toFun f := ⟨fun x => f.val (SemidirectProduct.inl x), by
    intro p x
    change f.val (SemidirectProduct.inl ((p : S) * x)) =
      X (lowerHom phi P 1 p) (f.val (SemidirectProduct.inl x))
    rw [map_mul]
    exact f.property (lowerHom phi P 1 p) (SemidirectProduct.inl x)⟩
  map_add' f g := Subtype.ext rfl
  map_smul' c f := Subtype.ext rfl

def prolongation :
    Representation.coindV P.subtype (X.comp (lowerHom phi P 1)) →ₗ[K]
      Representation.coindV (carrier phi P 1).subtype X where
  toFun f := ⟨fun a => X (rightLift phi P a.right) (f.val (tail phi a)), by
    intro h a
    change X (rightLift phi P ((h : Ambient phi) * a).right)
        (f.val (tail phi ((h : Ambient phi) * a))) =
      X h (X (rightLift phi P a.right) (f.val (tail phi a)))
    rw [tail_mul phi P hP]
    have hf : f.val ((transitionElement phi P hP h a : S) * tail phi a) =
        X (lowerHom phi P 1 (transitionElement phi P hP h a)) (f.val (tail phi a)) :=
      f.property (transitionElement phi P hP h a) (tail phi a)
    rw [hf]
    calc
      X (rightLift phi P ((h : Ambient phi) * a).right)
          (X (lowerHom phi P 1 (transitionElement phi P hP h a)) (f.val (tail phi a))) =
          X (rightLift phi P ((h : Ambient phi) * a).right *
            lowerHom phi P 1 (transitionElement phi P hP h a)) (f.val (tail phi a)) :=
        (LinearMap.congr_fun (X.map_mul _ _) _).symm
      _ = X h (X (rightLift phi P a.right) (f.val (tail phi a))) := by
        rw [transition_mul phi P hP, map_mul]
        rfl⟩
  map_add' f g := by
    apply Subtype.ext
    funext a
    exact map_add (X (rightLift phi P a.right)) _ _
  map_smul' c f := by
    apply Subtype.ext
    funext a
    exact map_smul (X (rightLift phi P a.right)) c _

def restrictionEquiv :
    Representation.coindV (carrier phi P 1).subtype X ≃ₗ[K]
      Representation.coindV P.subtype (X.comp (lowerHom phi P 1)) where
  toLinearMap := restriction phi P X
  invFun := prolongation phi P hP X
  left_inv f := by
    apply Subtype.ext
    funext a
    change X (rightLift phi P a.right) (f.val (SemidirectProduct.inl (tail phi a))) = f.val a
    exact (f.property (rightLift phi P a.right)
      (SemidirectProduct.inl (tail phi a))).symm.trans
        (congrArg f.val (decomposition phi P a))
  right_inv f := by
    apply Subtype.ext
    funext x
    change X (rightLift phi P 1) (f.val x) = f.val x
    rw [map_one, map_one]
    rfl

theorem restrictionEquiv_apply
    (f : Representation.coindV (carrier phi P 1).subtype X) (x : S) :
    (restrictionEquiv phi P hP X f).val x = f.val (SemidirectProduct.inl x) := rfl

theorem restrictionEquiv_symm_apply
    (f : Representation.coindV P.subtype (X.comp (lowerHom phi P 1))) (a : Ambient phi) :
    ((restrictionEquiv phi P hP X).symm f).val a =
      X (rightLift phi P a.right) (f.val (tail phi a)) := rfl

theorem restriction_normal_apply
    (s : S) (f : Representation.coindV (carrier phi P 1).subtype X) :
    restrictionEquiv phi P hP X
        (Representation.coind (carrier phi P 1).subtype X (SemidirectProduct.inl s) f) =
      Representation.coind P.subtype (X.comp (lowerHom phi P 1)) s
        (restrictionEquiv phi P hP X f) := by
  apply Subtype.ext
  funext x
  change f.val (SemidirectProduct.inl x * SemidirectProduct.inl s) =
    f.val (SemidirectProduct.inl (x * s))
  rw [map_mul]

theorem restriction_generator_apply
    (f : Representation.coindV (carrier phi P 1).subtype X) (x : S) :
    (restrictionEquiv phi P hP X
      (Representation.coind (carrier phi P 1).subtype X
        (SemidirectProduct.inr (generatorAut phi)) f)).val x =
      X (generator phi P 1) ((restrictionEquiv phi P hP X f).val (phi.symm x)) := by
  have he : (SemidirectProduct.inl x : Ambient phi) *
        SemidirectProduct.inr (generatorAut phi) =
      SemidirectProduct.inr (generatorAut phi) * SemidirectProduct.inl (phi.symm x) := by
    apply SemidirectProduct.ext
    · change x * 1 = 1 * phi (phi.symm x)
      rw [mul_one, MulEquiv.apply_symm_apply, one_mul]
    · change (1 : Subgroup.zpowers phi) * generatorAut phi = generatorAut phi * 1
      rw [one_mul, mul_one]
  change f.val (SemidirectProduct.inl x * SemidirectProduct.inr (generatorAut phi)) =
    X (generator phi P 1) (f.val (SemidirectProduct.inl (phi.symm x)))
  rw [he]
  exact f.property (generator phi P 1) (SemidirectProduct.inl (phi.symm x))

end Feit.CyclicLiftCoinductionR25
