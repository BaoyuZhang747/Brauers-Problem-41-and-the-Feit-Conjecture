import Feit.CyclicLatticeCokernelR8

/-! The integral elimination is natural for maps of the actual cyclic
diagrams. A separate inverse identity applies only after the two
differences have actual inverses, as in the rational lattice calculation.
No integral pullback is inverted and no torus or series identification
is supplied by these additive-group calculations. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CyclicLatticeNaturalityR8
open CyclicLatticeCokernelR8
variable (M N : Type*) [AddCommGroup M] [AddCommGroup N]
variable (A : ℕ → M →+ M) (wrap : M →+ M)
variable (A' : ℕ → N →+ N) (wrap' : N →+ N)
variable (g : M →+ N)
variable (hA : ∀i x,g (A i x)=A' i (g x))
variable (hwrap : ∀x,g (wrap x)=wrap' (g x))

include hA in
theorem prefix_natural (i : ℕ) (x : M) :
    g (pullPrefix M A i x)=pullPrefix N A' i (g x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => simp only [prefix_succ,ih,hA]

def coordinates (r : ℕ) : (Fin (r+1) → M) →+ (Fin (r+1) → N) where
  toFun x i := g (x i)
  map_zero' := by ext i; exact map_zero g
  map_add' x y := by ext i; exact map_add g (x i) (y i)

include hA in
theorem total_natural (r : ℕ) (x : Fin (r+1) → M) :
    g (total M A r x)=total N A' r (coordinates M N g r x) := by
  change g (∑i,pullPrefix M A i.val (x i))=∑i,pullPrefix N A' i.val (g (x i))
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _=>prefix_natural M N A A' g hA i.val (x i))

include hA hwrap in
theorem shift_natural (r : ℕ) (x : Fin (r+1) → M) :
    coordinates M N g r (shift M A wrap r x)=
      shift N A' wrap' r (coordinates M N g r x) := by
  ext i
  cases i using Fin.lastCases with
  | last => simpa only [coordinates,AddMonoidHom.coe_mk,ZeroHom.coe_mk,shift_last]
      using hwrap (x 0)
  | cast i => simpa only [coordinates,AddMonoidHom.coe_mk,ZeroHom.coe_mk,shift_castSucc]
      using hA i.val (x i.succ)

include hA hwrap in
theorem difference_natural (r : ℕ) (x : Fin (r+1) → M) :
    coordinates M N g r (difference M A wrap r x)=
      difference N A' wrap' r (coordinates M N g r x) := by
  change coordinates M N g r (shift M A wrap r x-x)=_
  rw [map_sub,shift_natural M N A wrap A' wrap' g hA hwrap]
  rfl

include hA hwrap in
theorem monodromyDifference_natural (r : ℕ) (x : M) :
    g (monodromyDifference M A wrap r x)=monodromyDifference N A' wrap' r (g x) := by
  change g (pullPrefix M A r (wrap x)-x)=pullPrefix N A' r (wrap' (g x))-g x
  rw [map_sub,prefix_natural M N A A' g hA,hwrap]

def cyclicMap (r : ℕ) : cyclicCokernel M A wrap r →+ cyclicCokernel N A' wrap' r :=
  QuotientAddGroup.map _ _ (coordinates M N g r) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨coordinates M N g r x,(difference_natural M N A wrap A' wrap' g hA hwrap r x).symm⟩)

def originalMap (r : ℕ) : originalCokernel M A wrap r →+ originalCokernel N A' wrap' r :=
  QuotientAddGroup.map _ _ g (by
    rintro _ ⟨x,rfl⟩
    exact ⟨g x,(monodromyDifference_natural M N A wrap A' wrap' g hA hwrap r x).symm⟩)

theorem cokernel_natural (r : ℕ) (x : cyclicCokernel M A wrap r) :
    originalMap M N A wrap A' wrap' g hA hwrap r (cokernelEquiv M A wrap r x)=
      cokernelEquiv N A' wrap' r (cyclicMap M N A wrap A' wrap' g hA hwrap r x) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (difference M A wrap r).range x
  change QuotientAddGroup.mk' (monodromyDifference N A' wrap' r).range
    (g (total M A r x))=QuotientAddGroup.mk' (monodromyDifference N A' wrap' r).range
      (total N A' r (coordinates M N g r x))
  rw [total_natural M N A A' g hA]

/-- The manuscript's rational inverse formula. In applications the two
equivalences are inverses of L-1 and B0-1 over Q, not inverses of the
integral forward maps A_i. -/
theorem inverse_difference_first (r : ℕ)
    (D : (Fin (r+1) → M) ≃+ (Fin (r+1) → M)) (B : M ≃+ M)
    (hD : ∀x,D x=difference M A wrap r x)
    (hB : ∀x,B x=monodromyDifference M A wrap r x)
    (x : Fin (r+1) → M) :
    D.symm x 0=B.symm (total M A r x) := by
  apply B.injective
  rw [B.apply_symm_apply,hB]
  rw [←total_difference M A wrap r (D.symm x),←hD,D.apply_symm_apply]

end Feit.CyclicLatticeNaturalityR8
