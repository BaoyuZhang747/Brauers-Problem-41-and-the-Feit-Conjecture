import Feit.TrialityUnipotentOddDescentR33

/-! Restrict the literal rotation coordinates to the actual Frobenius-fixed
torus. Its entries descend to the same finite field; the existing scalar
norm theorem supplies every fixed parameter. The covariance hypothesis in
this internal deduction is instantiated by the two explicit coordinate
identities, never registered as a new published input. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityUnipotentOddTorusR33
open Matrix TrialityUnipotentOddCoordinatesR33 TrialityUnipotentOddDescentR33
open FiniteTorusCharacterFourierR3 FiniteTorusNormR3 ScalarTorusNormDescentR3
open FiniteFieldFixedMatricesR3
open scoped MatrixGroups BigOperators

variable {L : Type*} [Field L]

def parameterHom (tau : MulAut Lˣ) (f : ℕ) (i : L) (hi : i ^ 2 = -1)
    (h2 : (2 : L) ≠ 0) : fixedTorus tau f →* SL(3, L) :=
  (rotationHom i hi h2).comp (fixedTorus tau f).subtype

theorem parameter_covariance (tau : MulAut Lˣ) (f : ℕ) (i : L)
    (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0) (sigmaL : L ≃+* L)
    (hc : ∀ z : Lˣ, rotation i hi h2 (tau z) =
      SpecialLinearGroup.map sigmaL.toRingHom (rotation i hi h2 z))
    (t : fixedTorus tau f) :
    parameterHom tau f i hi h2 (torusAutomorphism tau f t) =
      SpecialLinearGroup.map sigmaL.toRingHom (parameterHom tau f i hi h2 t) :=
  hc t.val

theorem parameter_iterate (tau : MulAut Lˣ) (f : ℕ) (i : L)
    (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0) (sigmaL : L ≃+* L)
    (hc : ∀ z : Lˣ, rotation i hi h2 (tau z) =
      SpecialLinearGroup.map sigmaL.toRingHom (rotation i hi h2 z))
    (n : ℕ) (t : fixedTorus tau f) (a b : Fin 3) :
    parameterHom tau f i hi h2 ((torusAutomorphism tau f ^ n) t) a b =
      sigmaL^[n] (parameterHom tau f i hi h2 t a b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, parameter_covariance tau f i hi h2 sigmaL hc,
      Function.iterate_succ_apply']
    change sigmaL (parameterHom tau f i hi h2 ((torusAutomorphism tau f ^ n) t) a b) = _
    rw [ih]

theorem restriction_period (tau : MulAut Lˣ) (f : ℕ) :
    torusAutomorphism tau f ^ f = 1 := by
  apply MulEquiv.ext
  intro t
  exact torusAutomorphism_period tau f t

theorem restricted_norm_val (tau : MulAut Lˣ) (f : ℕ) (t : fixedTorus tau f) :
    (normProduct (torusAutomorphism tau f) f t).val = normProduct tau f t.val := by
  change (fixedTorus tau f).subtype (normProduct (torusAutomorphism tau f) f t) = _
  simp only [normProduct, map_prod]
  apply Finset.prod_congr rfl
  intro n hn
  exact torusAutomorphism_pow_val tau f n t

/-- Restrict the already proved scalar norm surjectivity to the same T_f. -/
theorem restricted_norm_surjective (tau : MulAut Lˣ) (f : ℕ)
    (hN : Function.Surjective (norm tau 1 f)) :
    ∀ y : fixedTorus tau f, torusAutomorphism tau f y = y →
      ∃ x : fixedTorus tau f, normProduct (torusAutomorphism tau f) f x = y := by
  intro y hy
  let y1 : fixedTorus tau 1 := ⟨y.val, by
    change tau^[1] y.val = y.val
    simpa only [Function.iterate_one, torusAutomorphism_val] using congrArg Subtype.val hy⟩
  obtain ⟨x, hx⟩ := hN y1
  let xf : fixedTorus tau f := ⟨x.val, by simpa only [one_mul] using x.property⟩
  refine ⟨xf, Subtype.ext ?_⟩
  rw [restricted_norm_val]
  have hv := congrArg Subtype.val hx
  change normProduct (tau ^ 1) f x.val = y.val at hv
  simpa only [pow_one] using hv

def negOne (tau : MulAut Lˣ) (f : ℕ) (hneg : tau (-1) = -1) : fixedTorus tau f :=
  ⟨-1, by
    change tau^[f] (-1) = -1
    rw [← aut_pow_apply]
    induction f with
    | zero => rfl
    | succ f ih => rw [pow_succ', MulAut.mul_apply, ih, hneg]⟩

theorem negOne_fixed (tau : MulAut Lˣ) (f : ℕ) (hneg : tau (-1) = -1) :
    torusAutomorphism tau f (negOne tau f hneg) = negOne tau f hneg :=
  Subtype.ext hneg

theorem parameter_neg_one (tau : MulAut Lˣ) (f : ℕ) (hneg : tau (-1) = -1)
    (i : L) (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0) :
    parameterHom tau f i hi h2 (negOne tau f hneg) =
      (TrialityUnipotentMatricesR33.oddMatrix : SL(3, L)) ^ 2 :=
  rotation_neg_one i hi h2

variable {F : Type*} [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]

theorem positive_frobenius_iterate (n : ℕ) (x : L) :
    (qFrobeniusEquiv F L)^[n] x = x ^ (Nat.card F ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', qFrobeniusEquiv_apply, ih,
      ← pow_mul, pow_succ]

/-- The entries lie in k because the actual parameter is f-periodic. -/
theorem parameter_entries_fixed {k : Type*} [Field k] [Finite k]
    (f : ℕ) (hcard : Nat.card k = Nat.card F ^ f)
    (tau : MulAut Lˣ) (i : L) (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0)
    (hc : ∀ z : Lˣ, rotation i hi h2 (tau z) =
      SpecialLinearGroup.map (qFrobeniusEquiv F L).toRingHom (rotation i hi h2 z))
    (t : fixedTorus tau f) (a b : Fin 3) :
    parameterHom tau f i hi h2 t a b ^ Nat.card k = parameterHom tau f i hi h2 t a b := by
  have h := parameter_iterate tau f i hi h2 (qFrobeniusEquiv F L) hc f t a b
  rw [torusAutomorphism_period, positive_frobenius_iterate] at h
  rw [hcard]
  exact h.symm

end Feit.TrialityUnipotentOddTorusR33
