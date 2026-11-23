import Feit.ConductorWidthMonomialIrreducible
import Feit.OrdinaryCoordinates
import Mathlib.GroupTheory.SemidirectProduct

/-! The actual orbit representation of a semidirect product, used for the
odd squarefree conductor-field example. Its basis is indexed by the acting
group and its diagonal weights are the conjugates of the supplied line. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidth.FieldOrbit

variable {N H : Type*} [Group N] [Group H]
  (a : H →* MulAut N) (ell : N →* ℂˣ)

abbrev Extension := N ⋊[a] H

def operator (x : Extension a) : Module.End ℂ (H → ℂ) where
  toFun v t := (ell (a t⁻¹ x.left) : ℂ) * v (x.right⁻¹ * t)
  map_add' _ _ := by ext t; simp [mul_add]
  map_smul' _ _ := by ext t; simp [mul_left_comm]

def representation : Representation ℂ (Extension a) (H → ℂ) where
  toFun := operator a ell
  map_one' := by
    ext v t
    simp [operator]
  map_mul' x y := by
    ext v t
    have he : a ((x.right⁻¹ * t)⁻¹) y.left = a t⁻¹ (a x.right y.left) := by
      rw [mul_inv_rev, inv_inv, map_mul]
      rfl
    change (ell (a t⁻¹ (x.left * a x.right y.left)) : ℂ) *
      v ((x.right * y.right)⁻¹ * t) =
      (ell (a t⁻¹ x.left) : ℂ) *
        ((ell (a ((x.right⁻¹ * t)⁻¹) y.left) : ℂ) *
          v (y.right⁻¹ * (x.right⁻¹ * t)))
    rw [he, map_mul, map_mul, Units.val_mul, mul_assoc, mul_inv_rev, mul_assoc]

@[simp] theorem representation_apply (x : Extension a) (v : H → ℂ) (t : H) :
    representation a ell x v t = (ell (a t⁻¹ x.left) : ℂ) * v (x.right⁻¹ * t) := rfl

@[simp] theorem representation_inl (n : N) (v : H → ℂ) (t : H) :
    representation a ell (SemidirectProduct.inl n) v t =
      (ell (a t⁻¹ n) : ℂ) * v t := by simp

@[simp] theorem representation_inr (h : H) (v : H → ℂ) (t : H) :
    representation a ell (SemidirectProduct.inr h) v t = v (h⁻¹ * t) := by simp

theorem representation_inr_single (h i : H) :
    representation a ell (SemidirectProduct.inr h) (Pi.single i 1) =
      Pi.single (h * i) 1 := by
  ext t
  by_cases ht : t = h * i
  · subst t; simp
  · have hi : h⁻¹ * t ≠ i := by
      intro he
      apply ht
      simpa [mul_assoc] using congrArg (fun x => h * x) he
    simp [Pi.single_apply, ht, hi, Ne.symm ht, Ne.symm hi]

variable [Fintype H]

theorem character_formula (x : Extension a) :
    (representation a ell).character x =
      if x.right = 1 then ∑ t : H, (ell (a t⁻¹ x.left) : ℂ) else 0 := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ H)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    Pi.basisFun_repr, Pi.basisFun_apply, representation_apply]
  by_cases hx : x.right = 1
  · simp [hx]
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro t _
    have ht : x.right⁻¹ * t ≠ t := by
      intro he
      apply hx
      have hi : x.right⁻¹ = 1 := mul_right_cancel (he.trans (one_mul t).symm)
      exact inv_eq_one.mp hi
    simp [Pi.single_apply, ht, Ne.symm ht]

theorem character_inl (n : N) :
    (representation a ell).character (SemidirectProduct.inl n) =
      ∑ t : H, (ell (a t n) : ℂ) := by
  rw [character_formula]
  simp only [SemidirectProduct.right_inl, SemidirectProduct.left_inl, if_pos rfl]
  exact Fintype.sum_equiv (Equiv.inv H) _ _ (fun _ => rfl)

variable [Finite N]

theorem irreducible
    (hsep : ∀ i j : H, i ≠ j → ∃ n : N, ell (a i n) ≠ ell (a j n)) :
    Representation.IsIrreducible (representation a ell) := by
  letI : Finite (Extension a) := Finite.of_equiv (N × H) SemidirectProduct.equivProd.symm
  letI : NeZero (Nat.card (Extension a) : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  apply Monomial.irreducible_of_diagonal_separation (representation a ell)
    (fun n => SemidirectProduct.inl n) (fun n i => (ell (a i⁻¹ n) : ℂ))
  · intro n v i; exact representation_inl a ell n v i
  · intro i j hij
    obtain ⟨n, hn⟩ := hsep i⁻¹ j⁻¹ (fun he => hij (inv_injective he))
    exact ⟨n, fun he => hn (Units.ext he)⟩
  · intro i j
    refine ⟨SemidirectProduct.inr (j * i⁻¹), ?_⟩
    simpa [mul_assoc] using representation_inr_single a ell (j * i⁻¹) i

end Feit.ConductorWidth.FieldOrbit

