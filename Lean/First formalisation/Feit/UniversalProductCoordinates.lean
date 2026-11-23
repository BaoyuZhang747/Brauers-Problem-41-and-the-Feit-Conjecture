import Feit.SimpleProductWreath
import Feit.UniversalIntermediateCover

/-! Coordinate formulas for universal-cover lifts, derived from uniqueness of the actual cover. -/
noncomputable section
namespace Feit.UniversalProductCoordinates
open Feit.SimpleProductAutomorphisms

universe u
variable {S T I : Type u} [Group S] [Finite S] [IsSimpleGroup S] [Group T]
  [Fintype I] [DecidableEq I]
  (C : UniversalPerfectCentralCover T S) (hna : ∃ x y : S, x*y ≠ y*x)

abbrev productProjection : (I → T) →* (I → S) := MonoidHom.piMap (fun _ : I => C.projection)
abbrev productCover : UniversalPerfectCentralCover (I → T) (I → S) :=
  productUniversalPerfectCentralCover (fun _ : I => C)

/-- The factor map is the genuine universal lift of the actual quotient factor automorphism. -/
def component (a : MulAut (I → S)) (i : I) : MulAut T := C.automorphismLift (componentAut a i)

/-- The explicit coordinate action, built before identifying it with the existing universal lift. -/
def action (a : MulAut (I → S)) : MulAut (I → T) where
  toFun x j := component C a ((permutation hna a).symm j) (x ((permutation hna a).symm j))
  invFun y i := (component C a i).symm (y (permutation hna a i))
  left_inv x := by funext i; simp
  right_inv y := by funext j; simp
  map_mul' x y := by funext j; exact map_mul _ _ _

@[simp] theorem action_coordinate (a : MulAut (I → S)) (x : I → T) (i : I) :
    action C hna a x (permutation hna a i) = component C a i (x i) := by
  simp [action]

/-- This coordinate action induces precisely the given quotient automorphism. -/
theorem action_projection (a : MulAut (I → S)) (x : I → T) :
    productProjection C (action C hna a x) = a (productProjection C x) := by
  funext j
  obtain ⟨i,rfl⟩ := (permutation hna a).surjective j
  change C.projection (action C hna a x (permutation hna a i)) = _
  rw [action_coordinate, component, C.automorphismLift_projection]
  exact (permutation_apply hna a (productProjection C x) i).symm

/-- Any actual cover automorphism inducing a is this explicit coordinate action. -/
theorem eq_action_of_projection (l : MulAut (I → T)) (a : MulAut (I → S))
    (hl : ∀ x, productProjection C (l x) = a (productProjection C x)) : l = action C hna a := by
  have h1 : l.toMonoidHom = (productCover (I := I) C).liftHom a :=
    (productCover C).liftHom_unique a l.toMonoidHom (MonoidHom.ext hl)
  have h2 : (action C hna a).toMonoidHom = (productCover (I := I) C).liftHom a :=
    (productCover C).liftHom_unique a (action C hna a).toMonoidHom
      (MonoidHom.ext (action_projection C hna a))
  apply MulEquiv.ext
  intro x
  exact congrArg (fun f : (I → T) →* (I → T) => f x) (h1.trans h2.symm)

theorem productLift_eq_action (a : MulAut (I → S)) :
    (productCover C).automorphismLift a = action C hna a :=
  eq_action_of_projection C hna _ a ((productCover C).automorphismLift_projection a)

/-- The lifted automorphism takes each actual cover factor to the same permuted factor. -/
theorem action_mulSingle (a : MulAut (I → S)) (i : I) (t : T) :
    action C hna a (Pi.mulSingle i t) = Pi.mulSingle (permutation hna a i) (component C a i t) := by
  funext j
  obtain ⟨k,rfl⟩ := (permutation hna a).surjective j
  rw [action_coordinate]
  by_cases hk : k=i
  · subst k; simp
  · have hp : permutation hna a k ≠ permutation hna a i := (permutation hna a).injective.ne hk
    simp [Pi.mulSingle_eq_of_ne hk, Pi.mulSingle_eq_of_ne hp]

theorem productLift_mulSingle (a : MulAut (I → S)) (i : I) (t : T) :
    (productCover C).automorphismLift a (Pi.mulSingle i t) =
      Pi.mulSingle (permutation hna a i) (component C a i t) := by
  rw [productLift_eq_action]
  exact action_mulSingle C hna a i t

end Feit.UniversalProductCoordinates
