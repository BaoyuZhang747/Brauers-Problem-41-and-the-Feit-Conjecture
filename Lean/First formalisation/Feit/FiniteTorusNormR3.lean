import Feit.FiniteTorusCharacterFourierR3

/-! Actual norms between finite-period fixed subgroups of a commutative
group automorphism. The product of conjugates lands in the smaller fixed
subgroup by telescoping. Characters inflate by the literal norm map and
this operation commutes with the actual Frobenius pullback. -/

noncomputable section
namespace Feit.FiniteTorusNormR3
open FiniteTorusCharacterFourierR3
open scoped BigOperators

variable {T : Type*} [CommGroup T]

def normProduct (ψ : MulAut T) (s : ℕ) (x : T) : T :=
  ∏ i ∈ Finset.range s, (ψ ^ i) x

@[simp] theorem normProduct_zero (ψ : MulAut T) (x : T) : normProduct ψ 0 x = 1 := by
  simp [normProduct]

theorem normProduct_succ (ψ : MulAut T) (s : ℕ) (x : T) :
    normProduct ψ (s + 1) x = normProduct ψ s x * (ψ ^ s) x := by
  exact Finset.prod_range_succ _ _

theorem normProduct_mul (ψ : MulAut T) (s : ℕ) (x y : T) :
    normProduct ψ s (x*y) = normProduct ψ s x * normProduct ψ s y := by
  simp only [normProduct, map_mul, Finset.prod_mul_distrib]

/-- The endpoint term is the sole obstruction to fixedness of the norm. -/
theorem normProduct_telescoping (ψ : MulAut T) (s : ℕ) (x : T) :
    ψ (normProduct ψ s x) * x = normProduct ψ s x * (ψ ^ s) x := by
  induction s with
  | zero => simp [normProduct]
  | succ s ih =>
    rw [normProduct_succ, map_mul]
    have hstep : ψ ((ψ ^ s) x) = (ψ ^ (s+1)) x := by
      rw [pow_succ', MulAut.mul_apply]
    rw [mul_right_comm, ih, hstep]

theorem normProduct_fixed (ψ : MulAut T) (s : ℕ) (x : T)
    (hx : (ψ ^ s) x = x) : ψ (normProduct ψ s x) = normProduct ψ s x := by
  apply mul_right_cancel (b := x)
  rw [normProduct_telescoping, hx]

theorem normProduct_commute (ψ θ : MulAut T) (hc : Commute ψ θ) (s : ℕ) (x : T) :
    normProduct ψ s (θ x) = θ (normProduct ψ s x) := by
  simp only [normProduct, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change ((ψ ^ i) * θ) x = (θ * (ψ ^ i)) x
  rw [(hc.pow_left i).eq]

/-- N_(rs/r), on the existing literal fixed-subgroup carriers. -/
def norm (φ : MulAut T) (r s : ℕ) : fixedTorus φ (r*s) →* fixedTorus φ r where
  toFun x := ⟨normProduct (φ ^ r) s x.val, by
    change φ^[r] (normProduct (φ ^ r) s x.val) = normProduct (φ ^ r) s x.val
    rw [← aut_pow_apply]
    apply normProduct_fixed
    rw [← pow_mul, aut_pow_apply]
    exact x.property⟩
  map_one' := by apply Subtype.ext; simp [normProduct]
  map_mul' x y := Subtype.ext (normProduct_mul _ _ _ _)

@[simp] theorem norm_val (φ : MulAut T) (r s : ℕ) (x : fixedTorus φ (r*s)) :
    (norm φ r s x).val = ∏ i ∈ Finset.range s, (φ ^ (r*i)) x.val := by
  change normProduct (φ ^ r) s x.val = _
  simp only [normProduct, ← pow_mul]

theorem norm_frobenius (φ : MulAut T) (r s : ℕ) (x : fixedTorus φ (r*s)) :
    norm φ r s (torusAutomorphism φ (r*s) x) =
      torusAutomorphism φ r (norm φ r s x) := by
  apply Subtype.ext
  exact normProduct_commute (φ ^ r) φ ((Commute.refl φ).pow_left r) s x.val

variable {C : Type*} [CommGroup C]

/-- Actual character inflation along the norm, with no duality choice. -/
def inflate (φ : MulAut T) (r s : ℕ) (χ : fixedTorus φ r →* C) :
    fixedTorus φ (r*s) →* C := χ.comp (norm φ r s)

@[simp] theorem inflate_apply (φ : MulAut T) (r s : ℕ) (χ : fixedTorus φ r →* C)
    (x : fixedTorus φ (r*s)) : inflate φ r s χ x = χ (norm φ r s x) := rfl

def inflateHom (φ : MulAut T) (r s : ℕ) :
    (fixedTorus φ r →* C) →* (fixedTorus φ (r*s) →* C) where
  toFun := inflate φ r s
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

theorem inflate_frobenius (φ : MulAut T) (r s : ℕ) (χ : fixedTorus φ r →* C) :
    inflate φ r s (χ.comp (torusAutomorphism φ r).toMonoidHom) =
      (inflate φ r s χ).comp (torusAutomorphism φ (r*s)).toMonoidHom := by
  ext x
  change χ (torusAutomorphism φ r (norm φ r s x)) =
    χ (norm φ r s (torusAutomorphism φ (r*s) x))
  rw [norm_frobenius]

end Feit.FiniteTorusNormR3
