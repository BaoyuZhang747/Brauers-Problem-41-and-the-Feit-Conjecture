import Feit.EvenDOriginalRationalSymmetryR49
import Feit.EvenDOriginalPlaneTorusInversionR50
import Mathlib.Algebra.Module.Submodule.Equiv

/-! Same-vector restriction in original D6. The actual symmetry preserves
every subspace containing v, fixes its polar orthogonal complement, and has
order two on a subspace containing a polar partner of v. In the manuscript
this is the SAME rational nondegenerate plane. Plane existence and its torus
coordinates remain the precise Taylor source application, not new inputs
asserting a restricted symmetry or its order. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalSymmetrySubspaceR50
open EvenDOriginalRationalSymmetryR49

variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  (B : V →ₗ[K] V →ₗ[K] K) (Q : V → K) (v : V) (hvv : B v v=0)
  (P : Submodule K V) (hvP : v∈P)

include hvP in
theorem original_subspace_stable : P.map (symmetry B Q v hvv).toLinearMap=P := by
  have hm (x : V) (hx : x∈P) : symmetry B Q v hvv x∈P := by
    rw [symmetry_apply]
    exact P.add_mem hx (P.smul_mem _ hvP)
  apply le_antisymm
  · rintro x ⟨y,hy,rfl⟩
    exact hm y hy
  · intro x hx
    exact Submodule.mem_map.mpr ⟨symmetry B Q v hvv x,hm x hx,
      original_symmetry_involutive B Q v hvv x⟩

def restrictedSymmetry : P ≃ₗ[K] P :=
  (symmetry B Q v hvv).ofSubmodules P P (original_subspace_stable B Q v hvv P hvP)

theorem original_restriction (x : P) :
    (restrictedSymmetry B Q v hvv P hvP x : V)=symmetry B Q v hvv x := rfl

include hvP in
theorem original_complement_fixed (x : V) (hx : ∀ y∈P, B x y=0) :
    symmetry B Q v hvv x=x := by
  rw [symmetry_apply,coefficient_apply,hx v hvP,zero_div,zero_smul,add_zero]

theorem original_restricted_involutive :
    Function.Involutive (restrictedSymmetry B Q v hvv P hvP) := by
  intro x
  apply Subtype.ext
  exact original_symmetry_involutive B Q v hvv x

theorem original_restricted_order_two (hQ0 : Q 0=0) (hv : Q v≠0)
    (w : V) (hwP : w∈P) (hwv : B w v≠0) :
    orderOf (restrictedSymmetry B Q v hvv P hvP)=2 := by
  have hv0 : v≠0 := by
    intro he
    exact hv (by simpa only [he] using hQ0)
  have hdelta : coefficient B Q v w • v≠0 :=
    smul_ne_zero (by rw [coefficient_apply]; exact div_ne_zero hwv hv) hv0
  have hne : restrictedSymmetry B Q v hvv P hvP≠1 := by
    intro he
    have hpoint := congrArg (fun a : P ≃ₗ[K] P => a ⟨w,hwP⟩) he
    have hjw : symmetry B Q v hvv w=w := congrArg Subtype.val hpoint
    rw [symmetry_apply] at hjw
    exact hdelta (add_left_cancel (hjw.trans (add_zero w).symm))
  have htwo : (restrictedSymmetry B Q v hvv P hvP)^2=1 := by
    ext x
    exact congrArg Subtype.val (original_restricted_involutive B Q v hvv P hvP x)
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime htwo hne

theorem original_restricted_isometry (hv : Q v≠0)
    (hquadratic : ∀ (x : V) (c : K), Q (x+c • v)=Q x+c^2*Q v+c*B x v)
    (x : P) : Q (restrictedSymmetry B Q v hvv P hvP x : V)=Q x :=
  original_symmetry_isometry B Q v hvv hv hquadratic x

#check original_subspace_stable
#check restrictedSymmetry
#check original_restriction
#check original_complement_fixed
#check original_restricted_involutive
#check original_restricted_order_two
#check original_restricted_isometry
end Feit.EvenDOriginalSymmetrySubspaceR50
