import Feit.SkewFixedPoints

/-! Actual restriction to the fixed subgroup of an endomorphism. Bijectivity
of the commuting map gives an automorphism without inverting the fixed
endomorphism. A fixed conjugator acts by its ordinary inner automorphism. -/
noncomputable section
namespace Feit.CommutingFixedRestrictionR12
open SkewFixedPoints

variable {G : Type*} [Group G]
variable (F sigma : G →* G) (hcomm : Function.Commute F sigma)

def restriction : fixedSubgroup F →* fixedSubgroup F where
  toFun x := ⟨sigma x.val, by
    change F (sigma x.val) = sigma x.val
    have hx : F x.val = x.val := x.property
    rw [hcomm x.val, hx]⟩
  map_one' := Subtype.ext (map_one sigma)
  map_mul' x y := Subtype.ext (map_mul sigma x.val y.val)

@[simp] theorem restriction_val (x : fixedSubgroup F) :
    (restriction F sigma hcomm x).val = sigma x.val := rfl

theorem restriction_bijective (hbij : Function.Bijective sigma) :
    Function.Bijective (restriction F sigma hcomm) := by
  constructor
  · intro x y h
    apply Subtype.ext
    exact hbij.1 (congrArg Subtype.val h)
  · intro x
    obtain ⟨y, hy⟩ := hbij.2 x.val
    have hfy : F y = y := by
      apply hbij.1
      rw [← hcomm y, hy]
      exact x.property
    exact ⟨⟨y, hfy⟩, Subtype.ext hy⟩

def automorphism (hbij : Function.Bijective sigma) : MulAut (fixedSubgroup F) :=
  MulEquiv.ofBijective (restriction F sigma hcomm)
    (restriction_bijective F sigma hcomm hbij)

@[simp] theorem automorphism_val (hbij : Function.Bijective sigma)
    (x : fixedSubgroup F) :
    (automorphism F sigma hcomm hbij x).val = sigma x.val := rfl

theorem automorphism_pow_val (hbij : Function.Bijective sigma)
    (r : ℕ) (x : fixedSubgroup F) :
    ((automorphism F sigma hcomm hbij ^ r) x).val = sigma^[r] x.val := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', MulAut.mul_apply, automorphism_val, ih,
      Function.iterate_succ_apply']

theorem automorphism_power (hbij : Function.Bijective sigma) (r : ℕ)
    (hpower : ∀ x : G, sigma^[r] x = F x) :
    automorphism F sigma hcomm hbij ^ r = 1 := by
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  rw [automorphism_pow_val, hpower]
  exact x.property

def inner (h : G) (hfixed : F h = h) : MulAut (fixedSubgroup F) :=
  MulAut.conj (⟨h, hfixed⟩ : fixedSubgroup F)

@[simp] theorem inner_val (h : G) (hfixed : F h = h) (x : fixedSubgroup F) :
    (inner F h hfixed x).val = h * x.val * h⁻¹ := rfl

theorem inner_intertwines (hbij : Function.Bijective sigma)
    (tau : G →* G) (htcomm : Function.Commute F tau)
    (htbij : Function.Bijective tau) (h : G) (hfixed : F h = h)
    (hsquare : ∀ x : G, sigma (h * x * h⁻¹) = h * tau x * h⁻¹) :
    automorphism F sigma hcomm hbij * inner F h hfixed =
      inner F h hfixed * automorphism F tau htcomm htbij := by
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  exact hsquare x.val

theorem inner_conjugate (hbij : Function.Bijective sigma)
    (tau : G →* G) (htcomm : Function.Commute F tau)
    (htbij : Function.Bijective tau) (h : G) (hfixed : F h = h)
    (hsquare : ∀ x : G, sigma (h * x * h⁻¹) = h * tau x * h⁻¹) :
    (inner F h hfixed)⁻¹ * automorphism F sigma hcomm hbij * inner F h hfixed =
      automorphism F tau htcomm htbij := by
  rw [mul_assoc, inner_intertwines F sigma hcomm hbij tau htcomm htbij h hfixed hsquare]
  group

end Feit.CommutingFixedRestrictionR12
