import Feit.FiniteTorusNormR3
import Mathlib.GroupTheory.OrderOfElement

/-! A fixed tuple with prescribed total product, built from the literal
permutation/coefficient action and the already-defined scalar torus norm.
The permutation period need not be the minimal period of the chosen index. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.PermutationDiagonalNormR7
open FiniteTorusNormR3 FiniteTorusCharacterFourierR3

variable (I T : Type*) [Fintype I] [DecidableEq I] [CommGroup T]

def tupleAction (e : Equiv.Perm I) (τ : MulAut T) : MulAut (I → T) where
  toFun d i := τ (d (e.symm i))
  invFun d i := τ.symm (d (e i))
  left_inv d := by funext i; simp
  right_inv d := by funext i; simp
  map_mul' d c := by funext i; exact map_mul τ _ _

def total : (I → T) →* T where
  toFun d := ∏ i,d i
  map_one' := by simp
  map_mul' d c := Finset.prod_mul_distrib

theorem total_action (e : Equiv.Perm I) (τ : MulAut T) (d : I → T) :
    total I T (tupleAction I T e τ d)=τ (total I T d) := by
  change (∏ i,τ (d (e.symm i)))=τ (∏ i,d i)
  rw [← map_prod]
  exact congrArg τ (Equiv.prod_comp e.symm d)

theorem total_power (e : Equiv.Perm I) (τ : MulAut T) (r : ℕ) (d : I → T) :
    total I T (((tupleAction I T e τ)^r) d)=(τ^r) (total I T d) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',pow_succ']
    change total I T (tupleAction I T e τ (((tupleAction I T e τ)^r) d))=_
    rw [total_action,ih]
    rfl

theorem tupleAction_power (e : Equiv.Perm I) (τ : MulAut T)
    (r : ℕ) (d : I → T) (i : I) :
    (((tupleAction I T e τ)^r) d) i=(τ^r) (d ((e^r).symm i)) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',pow_succ',pow_succ']
    change τ ((((tupleAction I T e τ)^r) d) (e.symm i))=_
    rw [ih]
    rfl

def seed (i₀ : I) (u : T) : I → T := fun i => if i=i₀ then u else 1

theorem total_seed (i₀ : I) (u : T) : total I T (seed I T i₀ u)=u := by
  simp [total,seed]

theorem seed_periodic (e : Equiv.Perm I) (τ : MulAut T) (r : ℕ)
    (he : e^r=1) (i₀ : I) (u : T) (hu : (τ^r) u=u) :
    ((tupleAction I T e τ)^r) (seed I T i₀ u)=seed I T i₀ u := by
  funext i
  rw [tupleAction_power,he]
  change (τ^r) (seed I T i₀ u i)=seed I T i₀ u i
  by_cases hi : i=i₀ <;> simp only [seed,hi,if_true,if_false,map_one,hu]

theorem total_norm (e : Equiv.Perm I) (τ : MulAut T) (r : ℕ) (d : I → T) :
    total I T (normProduct (tupleAction I T e τ) r d)=
      normProduct τ r (total I T d) := by
  simp only [normProduct,map_prod,total_power]

theorem exists_fixed_total (e : Equiv.Perm I) (τ : MulAut T) (r : ℕ)
    (he : e^r=1) (i₀ : I) (hNorm : Function.Surjective (norm τ 1 r))
    (b : T) (hb : τ b=b) :
    ∃ d : I → T,tupleAction I T e τ d=d ∧ total I T d=b := by
  let y : fixedTorus τ 1 := ⟨b,by
    change τ^[1] b=b
    simpa only [Function.iterate_one] using hb⟩
  obtain ⟨u,hu⟩ := hNorm y
  have hp : (τ^r) u.val=u.val := by
    have h := u.property
    change τ^[1*r] u.val=u.val at h
    simpa only [one_mul,← aut_pow_apply] using h
  refine ⟨normProduct (tupleAction I T e τ) r (seed I T i₀ u.val),
    normProduct_fixed _ _ _ (seed_periodic I T e τ r he i₀ u.val hp),?_⟩
  rw [total_norm,total_seed]
  have h := congrArg Subtype.val hu
  change normProduct (τ^1) r u.val=b at h
  simpa only [pow_one] using h

end Feit.PermutationDiagonalNormR7
