import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Group.Commute.Units

/-! Adjoining a positive-degree root of a unit gives an injective extension
of any nontrivial commutative ring. The root itself is a unit. This is a
literal monic quotient construction, including rings with nilpotents. -/

noncomputable section
namespace Feit.UnitRootInjectiveExtensionR7
open Polynomial

variable (A : Type*) [CommRing A] (n : ℕ) (u : Aˣ)

def polynomial : A[X] := X^n-C (u:A)

abbrev Extension := AdjoinRoot (polynomial A n u)

def embed : A →+* Extension A n u := AdjoinRoot.of (polynomial A n u)

theorem embed_injective [Nontrivial A] (hn : 0<n) :
    Function.Injective (embed A n u) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  have h := AdjoinRoot.mk_ne_zero_of_natDegree_lt
    (monic_X_pow_sub_C (u:A) hn.ne') (C_ne_zero.mpr hne)
    (by simpa only [natDegree_C,natDegree_X_pow_sub_C] using hn)
  exact h ha

theorem root_pow :
    (AdjoinRoot.root (polynomial A n u))^n=embed A n u (u:A) := by
  have h := AdjoinRoot.eval₂_root (polynomial A n u)
  change (X^n-C (u:A)).eval₂ (embed A n u) (AdjoinRoot.root (polynomial A n u))=0 at h
  simpa only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero] using h

theorem root_isUnit (hn : 0<n) : IsUnit (AdjoinRoot.root (polynomial A n u)) := by
  apply (isUnit_pow_iff hn.ne').mp
  rw [root_pow]
  exact u.isUnit.map (embed A n u)

def rootUnit (hn : 0<n) : (Extension A n u)ˣ := (root_isUnit A n u hn).unit

theorem rootUnit_pow (hn : 0<n) :
    (rootUnit A n u hn)^n=Units.map (embed A n u).toMonoidHom u := by
  apply Units.ext
  change ((root_isUnit A n u hn).unit.val)^n=embed A n u (u:A)
  rw [IsUnit.unit_spec,root_pow]

end Feit.UnitRootInjectiveExtensionR7
