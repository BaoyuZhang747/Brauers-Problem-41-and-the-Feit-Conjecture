import Feit.B3CliffordFactorCommutationR44
import Feit.B3FixedTorusLangLiftsR43
import Feit.SwappedFiniteFieldNorm

/-! The literal restriction-of-scalars torus coordinates in the faithful B3
construction. Positive Frobenius swaps the two coordinates and raises each
to p; the embedded quadratic-field diagonal is (x,x^p), hence fixed.
The same element is placed in the genuine f-fixed torus used by R43 Lang.
Even Clifford support also gives the required torus/root commutation.
No finite norm, fixed-diagonal or commutation conclusion is supplied. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3OriginalTorusCoordinatesR44
open FiniteTorusCharacterFourierR3 FiniteTorusNormR3

variable {K L T : Type*} [Field K] [Finite K] [Field L] [Algebra K L] [CommGroup T]
  (p : ℕ) (hK : Nat.card K = p ^ 2)
  (coordinate : T ≃* (Lˣ × Lˣ)) (psi : MulAut T)
  (hFrobenius : ∀ t, coordinate (psi t) =
    SwappedFiniteFieldNorm.action p (coordinate t))

def diagonalPoint (x : Kˣ) : T :=
  coordinate.symm (Units.map (algebraMap K L).toMonoidHom x,
    (Units.map (algebraMap K L).toMonoidHom x) ^ p)

include hK hFrobenius in
theorem diagonalPoint_fixed (x : Kˣ) :
    psi (diagonalPoint p coordinate x) = diagonalPoint p coordinate x := by
  have hx : x ^ (p ^ 2) = x := by
    apply Units.ext
    letI := Fintype.ofFinite K
    simpa only [Units.val_pow_eq_pow_val, ← hK, Nat.card_eq_fintype_card] using
      FiniteField.pow_card (x : K)
  apply coordinate.injective
  rw [hFrobenius]
  simp only [diagonalPoint, coordinate.apply_symm_apply]
  apply Prod.ext
  · change ((Units.map (algebraMap K L).toMonoidHom x) ^ p) ^ p =
      Units.map (algebraMap K L).toMonoidHom x
    rw [← pow_mul, ← pow_two, ← map_pow, hx]
  · rfl

def finiteDiagonal (f : ℕ) (x : Kˣ) : fixedTorus psi f :=
  ⟨diagonalPoint p coordinate x, by
    change psi^[f] _ = _
    induction f with
    | zero => rfl
    | succ f ih =>
      rw [Function.iterate_succ_apply', ih, diagonalPoint_fixed p hK coordinate psi hFrobenius]⟩

@[simp] theorem finiteDiagonal_val (f : ℕ) (x : Kˣ) :
    (finiteDiagonal p hK coordinate psi hFrobenius f x).val = diagonalPoint p coordinate x := rfl

theorem finiteDiagonal_fixed (f : ℕ) (x : Kˣ) :
    torusAutomorphism psi f (finiteDiagonal p hK coordinate psi hFrobenius f x) =
      finiteDiagonal p hK coordinate psi hFrobenius f x := by
  apply Subtype.ext
  exact diagonalPoint_fixed p hK coordinate psi hFrobenius x

/-- The norm comes from Lang on the literal coordinate torus and is
already inside the correct fixed subgroup; no ambient model is changed. -/
theorem exists_fixed_diagonal_norm (f : ℕ)
    (hLang : ∀ t : T, ∃ b : T, b⁻¹ * (psi ^ f) b = t) (x : Kˣ) :
    ∃ g : fixedTorus psi f, normProduct (torusAutomorphism psi f) f g =
      finiteDiagonal p hK coordinate psi hFrobenius f x :=
  B3FixedTorusLangLiftsR43.fixed_norm_surjective psi f hLang
    (finiteDiagonal p hK coordinate psi hFrobenius f x)
    (finiteDiagonal_fixed p hK coordinate psi hFrobenius f x)

section Clifford
variable {k C I N : Type*} [Field k] [Ring C] [Algebra k C] [Fintype I] [Group N]
  (b : Module.Basis (Finset I) k C) (W V : Finset I) (hWV : Disjoint W V)
  (hmonomial : ∀ s t : Finset I, Disjoint s t →
    b s * b t = (-1 : C) ^ (s.card * t.card) * (b t * b s))
  (clifford : N →* Cˣ) (hclifford : Function.Injective clifford)

include hWV hmonomial hclifford in
theorem torus_root_commute (t u : N)
    (hT : ∀ s, b.repr (clifford t : C) s ≠ 0 → s ⊆ W ∧ Even s.card)
    (hU : ∀ s, b.repr (clifford u : C) s ≠ 0 → s ⊆ V ∧ Even s.card) :
    Commute t u := by
  apply hclifford
  apply Units.ext
  simpa only [map_mul, Units.val_mul] using
    (B3CliffordFactorCommutationR44.even_supported_commute b W V hWV hmonomial
      (clifford t : C) (clifford u : C) hT hU).eq
end Clifford

end Feit.B3OriginalTorusCoordinatesR44
