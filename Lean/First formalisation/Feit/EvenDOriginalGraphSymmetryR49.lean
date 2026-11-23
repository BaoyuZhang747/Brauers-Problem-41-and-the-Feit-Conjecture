import Feit.EvenDOriginalRationalSymmetryR49
import Mathlib.Tactic.Push

/-! Original D6 nonsingular-vector selection and symmetry on the SAME
rational 1-eigenspace W. Polar nondegeneracy on W produces a nonsingular
rational vector internally, then the actual literal symmetry producer
returns the same-s centralizing odd-Dickson isometry. The actual rational
1-eigenspace identification and its nondegeneracy remain explicit original
geometric inputs; the orthogonal block decomposition is not assumed proved.
-/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalGraphSymmetryR49
open EvenDOriginalRationalSymmetryR49

variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

theorem original_nonsingular_one_space_vector
    (B : V →ₗ[K] V →ₗ[K] K) (Q : V → K)
    (hpolar : ∀ x y, Q (x+y)=Q x+Q y+B x y)
    (W : Submodule K V) [Nontrivial W]
    (hnondegenerate : ∀ v : W, v≠0 → ∃ x : W, B x v≠0) :
    ∃ v : W, Q v≠0 := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨v,hv⟩ := exists_ne (0 : W)
  obtain ⟨x,hx⟩ := hnondegenerate v hv
  have hsum : Q ((x : V)+(v : V))=0 := h (x+v)
  have hp := hpolar (x : V) (v : V)
  have hz : B (x : V) (v : V)=0 := by
    simpa only [hsum,h x,h v,zero_add] using hp.symm
  exact hx hz

theorem original_rational_odd_symmetry
    (B : V →ₗ[K] V →ₗ[K] K) (Q : V → K) (hQ0 : Q 0=0)
    (hpolar : ∀ x y, Q (x+y)=Q x+Q y+B x y)
    (halternating : ∀ v, B v v=0)
    (hquadratic : ∀ (v x : V) (c : K),
      Q (x+c • v)=Q x+c^2*Q v+c*B x v)
    (W : Submodule K V) [Nontrivial W]
    (hnondegenerate : ∀ v : W, v≠0 → ∃ x : W, B x v≠0)
    (s : V ≃ₗ[K] V) (hfixed : ∀ v : W, s v=v)
    (hsPolar : ∀ x y, B (s x) (s y)=B x y)
    (dickson : (V ≃ₗ[K] V) → ZMod 2)
    (hrank : ∀ g, (∀ x, Q (g x)=Q x) → dickson g=
      (Module.finrank K (LinearMap.range (g.toLinearMap-LinearMap.id)) : ZMod 2)) :
    ∃ v : W, Q v≠0 ∧ ∃ j : V ≃ₗ[K] V,
      (∀ x, j x=x+(B x v / Q v) • (v : V)) ∧
      Function.Involutive j ∧ (∀ x, Q (j x)=Q x) ∧
      (∀ x, j (s x)=s (j x)) ∧
      Module.finrank K (LinearMap.range (j.toLinearMap-LinearMap.id))=1 ∧
      dickson j=1 := by
  obtain ⟨v,hv⟩ := original_nonsingular_one_space_vector B Q hpolar W hnondegenerate
  have hv0 : v≠0 := by
    intro h
    apply hv
    simpa only [h,ZeroMemClass.coe_zero] using hQ0
  obtain ⟨x,hx⟩ := hnondegenerate v hv0
  have hnondeg : ∃ x : V, B x (v : V)≠0 := ⟨x,hx⟩
  let j := symmetry B Q (v : V) (halternating v)
  refine ⟨v,hv,j,?_,original_symmetry_involutive B Q v (halternating v),
    original_symmetry_isometry B Q v (halternating v) hv (hquadratic v),
    original_symmetry_centralizes B Q v (halternating v) s (hfixed v)
      (fun x => hsPolar x v),
    original_symmetry_displacement_rank B Q hQ0 v (halternating v) hv hnondeg,
    original_symmetry_dickson_one B Q hQ0 v (halternating v) hv hnondeg
      (hquadratic v) dickson hrank⟩
  intro y
  exact (symmetry_apply B Q v (halternating v) y).trans
    (congrArg (fun c : K => y+c • (v : V)) (coefficient_apply B Q v y))

#check original_nonsingular_one_space_vector
#check original_rational_odd_symmetry
end Feit.EvenDOriginalGraphSymmetryR49
