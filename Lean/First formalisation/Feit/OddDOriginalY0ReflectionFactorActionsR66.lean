import Feit.OddDOriginalY0BasisFactorActionsR66
import Mathlib.Algebra.Ring.Action.ConjAct

/-! The original Y0 two-vector reflection calculation, on the SAME Spin lift b,
ordered primed monomial T and normalized plane factors R. The faithful Clifford
image of b is the actual product uPlus*u0. Unit squares and orthogonality give
the component basis actions; they are not supplied as action outcomes.

The positive q-Frobenius fixes the two vectors, so it fixes this SAME b and
commutes with conjugation by b. The rational twist F0 below is constructed
using a=s^2 and r=((q-1)/2)%2. This proves its commutation equation, not its
identification with an independently supplied rational model or dual cover.

The actual Spin membership of b is a precise Grove input. Membership and
projection of T/R/S (A1), the actual rational model/cover square (A4), and
canonical root coordinates/GM pairing (A5-A6) remain separate. Historical
collective acceptance does not close these native original deductions.
This candidate has not been compiled. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalY0ReflectionFactorActionsR66

private theorem inverse_two_vectors
    {A : Type*} [Ring A] {H : Type*} [Group H]
    (cliff : H →* A) (b : H) (u v : A)
    (hb : cliff b = u * v) (hu : u * u = 1) (hv : v * v = 1) :
    cliff (b⁻¹) = v * u := by
  have hleft : (v * u) * (u * v) = 1 := by
    calc
      (v * u) * (u * v) = v * (u * u) * v := by simp only [mul_assoc]
      _ = 1 := by rw [hu, mul_one, hv]
  calc
    cliff (b⁻¹) = 1 * cliff (b⁻¹) := (one_mul _).symm
    _ = ((v * u) * cliff b) * cliff (b⁻¹) := by rw [hb, hleft]
    _ = (v * u) * (cliff b * cliff (b⁻¹)) := mul_assoc _ _ _
    _ = v * u := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]

private theorem conjugate_second_vector
    {A : Type*} [Ring A] (u v : A)
    (hu : u * u = 1) (hv : v * v = 1) (huv : u * v = -(v * u)) :
    (u * v) * v * (v * u) = -v := by
  calc
    (u * v) * v * (v * u) = (u * (v * v)) * (v * u) := by
      simp only [mul_assoc]
    _ = u * (v * u) := by rw [hv, mul_one]
    _ = (u * v) * u := (mul_assoc _ _ _).symm
    _ = (-(v * u)) * u := by rw [huv]
    _ = -(v * (u * u)) := by simp only [neg_mul, mul_assoc]
    _ = -v := by rw [hu, mul_one]

private theorem conjugate_orthogonal_vector
    {A : Type*} [Ring A] (u v w : A)
    (hu : u * u = 1) (hv : v * v = 1)
    (huw : u * w = -(w * u)) (hvw : v * w = -(w * v)) :
    (u * v) * w * (v * u) = w := by
  have hcomm : (u * v) * w = w * (u * v) := by
    calc
      (u * v) * w = u * (v * w) := mul_assoc _ _ _
      _ = u * (-(w * v)) := by rw [hvw]
      _ = (-(u * w)) * v := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = (-(-(w * u))) * v := by rw [huw]
      _ = w * (u * v) := by rw [neg_neg, mul_assoc]
  have hinverse : (u * v) * (v * u) = 1 := by
    calc
      (u * v) * (v * u) = u * (v * v) * u := by simp only [mul_assoc]
      _ = 1 := by rw [hv, mul_one, hu]
  calc
    (u * v) * w * (v * u) = w * ((u * v) * (v * u)) := by
      rw [hcomm, mul_assoc]
    _ = w := by rw [hinverse, mul_one]

/-- Derive the original component factor actions and positive-Frobenius
compatibility from the actual two-vector Spin lift and Clifford relations.
The same s fixes a=s^2; no factor action, fixed-lift or commutation conclusion
is among the premises. -/
theorem original_reflection_factor_actions
    {K : Type*} [Field K] (p f : ℕ) [ExpChar K p]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 8) (hq : Odd (p ^ f))
    {A : Type*} [Ring A] [Algebra K A]
    {H : Type*} [Group H]
    (cliff : H →* A) (hCliff : Function.Injective cliff)
    (zDual : Subgroup.center H) (hScalar : cliff (zDual : H) = -1)
    (s : ℕ) (b : H) (uPlus u0 : A)
    (hB : cliff b = uPlus * u0)
    (hPlusSquare : uPlus * uPlus = 1) (hZeroSquare : u0 * u0 = 1)
    (hPlusZero : uPlus * u0 = -(u0 * uPlus))
    (Fq : H →* H) (Phi : A →+* A)
    (hIntertwine : ∀ h : H, cliff (Fq h) = Phi (cliff h))
    (hCoefficients : ∀ t : K,
      Phi (algebraMap K A t) = algebraMap K A (iterateFrobenius K p f t))
    (hFPlus : Phi uPlus = uPlus) (hFFirst : Phi u0 = u0)
    (tail : List A) (T : H) (hT : cliff T = u0 * tail.prod)
    (hPlusTail : ∀ v ∈ tail, uPlus * v = -(v * uPlus))
    (hZeroTail : ∀ v ∈ tail, u0 * v = -(v * u0))
    (hFTail : ∀ v ∈ tail, Phi v = v)
    (c : ℕ) (E J : Fin c → A) (R : Fin c → H)
    (hFactor : ∀ j : Fin c,
      cliff (R j) = algebraMap K A ((ζ + ζ⁻¹)⁻¹) * (1 + E j * J j))
    (hPlusE : ∀ j : Fin c, uPlus * E j = -(E j * uPlus))
    (hZeroE : ∀ j : Fin c, u0 * E j = -(E j * u0))
    (hPlusJ : ∀ j : Fin c, uPlus * J j = -(J j * uPlus))
    (hZeroJ : ∀ j : Fin c, u0 * J j = -(J j * u0))
    (hFE : ∀ j : Fin c, Phi (E j) = E j)
    (hFJ : ∀ j : Fin c, Phi (J j) = J j) :
    let a : ℕ := s ^ 2
    let k : MulAut H := MulAut.conj b
    let r : ℕ := ((p ^ f - 1) / 2) % 2
    let F0 : H →* H := (k ^ (a * r)).toMonoidHom.comp Fq
    k (zDual : H) = zDual ∧
    k T = (zDual : H) * T ∧
    (∀ j : Fin c, k (R j) = R j) ∧
    Fq T = T ∧
    (∀ j : Fin c,
      Fq (R j) = (zDual : H) ^ ((((p ^ f) * (p ^ f) - 1) / 8) % 2) * R j) ∧
    Fq b = b ∧
    F0.comp k.toMonoidHom = k.toMonoidHom.comp F0 := by
  intro a k r F0
  let B : Aˣ := {
    val := cliff b
    inv := cliff (b⁻¹)
    val_inv := by rw [← map_mul, mul_inv_cancel, map_one]
    inv_val := by rw [← map_mul, inv_mul_cancel, map_one] }
  let kA : A ≃ₐ[K] A :=
    MulSemiringAction.toAlgEquiv K A (ConjAct.toConjAct B)
  have hInner (w : A) : kA w = cliff b * w * cliff (b⁻¹) := by rfl
  have hInverse : cliff (b⁻¹) = u0 * uPlus :=
    inverse_two_vectors cliff b uPlus u0 hB hPlusSquare hZeroSquare
  have hComponent : ∀ h : H, cliff (k h) = kA (cliff h) := by
    intro h
    change cliff (b * h * b⁻¹) = kA (cliff h)
    rw [map_mul, map_mul, hInner]
  have hKFirst : kA u0 = -u0 := by
    rw [hInner, hB, hInverse]
    exact conjugate_second_vector uPlus u0 hPlusSquare hZeroSquare hPlusZero
  have hFixed (w : A) (hPlus : uPlus * w = -(w * uPlus))
      (hZero : u0 * w = -(w * u0)) : kA w = w := by
    rw [hInner, hB, hInverse]
    exact conjugate_orthogonal_vector uPlus u0 w hPlusSquare hZeroSquare hPlus hZero
  have hKTail : ∀ v ∈ tail, kA v = v :=
    fun v hv => hFixed v (hPlusTail v hv) (hZeroTail v hv)
  have hKE : ∀ j : Fin c, kA (E j) = E j :=
    fun j => hFixed (E j) (hPlusE j) (hZeroE j)
  have hKJ : ∀ j : Fin c, kA (J j) = J j :=
    fun j => hFixed (J j) (hPlusJ j) (hZeroJ j)
  have hActions := OddDOriginalY0BasisFactorActionsR66.original_basis_factor_actions
    p f ζ hζ hq cliff hCliff zDual hScalar k kA hComponent Fq Phi
    hIntertwine hCoefficients u0 tail T hT hKFirst hKTail hFFirst hFTail
    c E J R hFactor hKE hKJ hFE hFJ
  have hFqB : Fq b = b := by
    apply hCliff
    calc
      cliff (Fq b) = Phi (cliff b) := hIntertwine b
      _ = cliff b := by rw [hB, map_mul, hFPlus, hFFirst]
  have hFqK (h : H) : Fq (k h) = k (Fq h) := by
    change Fq (b * h * b⁻¹) = b * Fq h * b⁻¹
    rw [map_mul, map_mul, map_inv, hFqB]
  have hF0K : F0.comp k.toMonoidHom = k.toMonoidHom.comp F0 := by
    apply MonoidHom.ext
    intro h
    change (k ^ (a * r)) (Fq (k h)) = k ((k ^ (a * r)) (Fq h))
    rw [hFqK]
    have hPower : k ^ (a * r) * k = k * k ^ (a * r) :=
      (pow_succ k (a * r)).symm.trans (pow_succ' k (a * r))
    exact congrArg (fun t : MulAut H => t (Fq h)) hPower
  exact ⟨hActions.1, hActions.2.1, hActions.2.2.1, hActions.2.2.2.1,
    hActions.2.2.2.2, hFqB, hF0K⟩

end Feit.OddDOriginalY0ReflectionFactorActionsR66
