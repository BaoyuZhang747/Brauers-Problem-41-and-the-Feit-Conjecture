import Feit.UniversalProductCoordinates
import Feit.CenterQuotientAutomorphisms
import Feit.WreathFunctor

/-! The actual automorphism lifts of a perfect central extension embed into the cover wreath group. -/
noncomputable section
namespace Feit.ComponentWreathEmbedding
open Feit.SimpleProductAutomorphisms Feit.UniversalProductCoordinates

universe u
variable {S T I N : Type u} [Group S] [Finite S] [IsSimpleGroup S] [Group T] [Group N]
  [Fintype I] [DecidableEq I]
  (C : UniversalPerfectCentralCover T S) (hna : ∃ x y : S, x*y ≠ y*x)

include hna in
/-- A central surjection onto a product of nonabelian simple groups kills exactly the center. -/
theorem kernel_eq_center (φ : N →* (I → S)) (hφ : Function.Surjective φ)
    (hc : φ.ker ≤ Subgroup.center N) : φ.ker = Subgroup.center N := by
  apply le_antisymm hc
  intro n hn
  change φ n = 1
  funext i
  have hz : φ n i ∈ Subgroup.center S := by
    apply Subgroup.mem_center_iff.mpr
    intro s
    obtain ⟨x,hx⟩ := hφ (Pi.mulSingle i s)
    have h := congrArg (fun y : N => φ y i) (Subgroup.mem_center_iff.mp hn x)
    simpa only [map_mul, Pi.mul_apply, hx, Pi.mulSingle_eq_same] using h
  rw [SimpleProductAutomorphisms.center_eq_bot hna] at hz
  exact hz

variable (F : (I → T) →* N) (hF : Function.Surjective F)
  (φ : N →* (I → S)) (hc : φ.ker ≤ Subgroup.center N)
  (hcompat : φ.comp F = productProjection C)

include hcompat in
/-- Surjectivity of the simple quotient follows from the compatible universal product cover. -/
theorem quotient_surjective : Function.Surjective φ :=
  (productCover C).intermediate_projection_surjective F φ hcompat

/-- The actual induced action on the simple quotient, with its central kernel identified. -/
def quotientAction : MulAut N →* MulAut (I → S) :=
  CenterQuotientAutomorphisms.automorphismHom φ (quotient_surjective C F φ hcompat)
    (kernel_eq_center hna φ (quotient_surjective C F φ hcompat) hc)

@[simp] theorem quotientAction_projection (a : MulAut N) (n : N) :
    quotientAction C hna F φ hc hcompat a (φ n) = φ (a n) :=
  CenterQuotientAutomorphisms.automorphismHom_projection _ _ _ a n

/-- The explicit cover-coordinate wreath map on the original automorphism group. -/
def wreathHom : MulAut N →*
    PermutationWreathProduct (MulAut T) (MonoidHom.id (Equiv.Perm I)) :=
  (PermutationWreathProduct.mapCoefficients (MonoidHom.id (Equiv.Perm I)) C.automorphismLift).comp
    ((SimpleProductAutomorphisms.wreathHom hna).comp (quotientAction C hna F φ hc hcompat))

include hF in
theorem wreathHom_injective : Function.Injective (wreathHom C hna F φ hc hcompat) := by
  let : Group.IsPerfect (I → T) := (productCover C).perfect
  let : Group.IsPerfect N := Group.IsPerfect.ofSurjective (f := F) hF
  exact (PermutationWreathProduct.mapCoefficients_injective _ C.automorphismLift
    C.automorphismLift_injective).comp
      ((SimpleProductAutomorphisms.wreathHom_injective hna).comp
        (CenterQuotientAutomorphisms.automorphismHom_injective _ _ _))

/-- The previously constructed lift and this explicit coordinate action are the same automorphism. -/
theorem lift_eq_action (a : MulAut N) :
    componentAutomorphismLift (fun _ : I => C) F hF φ hc hcompat a =
      action C hna (quotientAction C hna F φ hc hcompat a) := by
  apply eq_action_of_projection C hna
  intro x
  calc
    productProjection C (componentAutomorphismLift (fun _ : I => C) F hF φ hc hcompat a x) =
        φ (F (componentAutomorphismLift (fun _ : I => C) F hF φ hc hcompat a x)) :=
      (congrArg (fun f : (I → T) →* (I → S) =>
        f (componentAutomorphismLift (fun _ : I => C) F hF φ hc hcompat a x)) hcompat).symm
    _ = φ (a (F x)) := congrArg φ (componentAutomorphismLift_projection _ F hF φ hc hcompat a x)
    _ = quotientAction C hna F φ hc hcompat a (φ (F x)) :=
      (quotientAction_projection C hna F φ hc hcompat a (F x)).symm
    _ = quotientAction C hna F φ hc hcompat a (productProjection C x) :=
      congrArg (quotientAction C hna F φ hc hcompat a)
        (congrArg (fun f : (I → T) →* (I → S) => f x) hcompat)

/-- Coordinate action of the actual universal-cover lift, in the exact wreath convention. -/
theorem lift_coordinate (a : MulAut N) (x : I → T) (i : I) :
    componentAutomorphismLift (fun _ : I => C) F hF φ hc hcompat a x
        ((wreathHom C hna F φ hc hcompat a).right i) =
      (wreathHom C hna F φ hc hcompat a).left i (x i) := by
  rw [lift_eq_action C hna F hF φ hc hcompat]
  exact action_coordinate C hna (quotientAction C hna F φ hc hcompat a) x i

/-- Actual cover factors are carried to the quotient-permuted cover factors, without an extra premise. -/
theorem lift_mulSingle (a : MulAut N) (i : I) (t : T) :
    componentAutomorphismLift (fun _ : I => C) F hF φ hc hcompat a (Pi.mulSingle i t) =
      Pi.mulSingle ((wreathHom C hna F φ hc hcompat a).right i)
        ((wreathHom C hna F φ hc hcompat a).left i t) := by
  rw [lift_eq_action C hna F hF φ hc hcompat]
  exact action_mulSingle C hna (quotientAction C hna F φ hc hcompat a) i t

end Feit.ComponentWreathEmbedding
