import Feit.OddDOriginalY0ReflectionFactorActionsR66
import Mathlib.Data.List.OfFn

/-! Positive-cover fixedness of the original Y0 parameter.
The same two-vector Spin lift and ordered T/R factors are retained. The actual
central cover kills scalar minusOne and commutes with the untwisted positive
q-Frobenius. The rational twist is constructed with the original x,a=s^2,r.

The SAME original F and sDual are retained: only exact F=FxBar and piSC(S)=sDual
transport the derived fixedness. These are original construction identities,
not a pointwise fixedness or charge premise. No component-label/inverter,
canonical torus/pairing, or general Spin construction is asserted here.
Historical collective acceptance does not complete those remaining deductions.
This frozen source has not been compiled. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalY0PositiveCoverR66

/-- The actual positive rational twist fixes the projected original product;
transport to the same supplied F/sDual uses only their exact construction identities. -/
theorem original_y0_positive_parameter_fixed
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
    (hFJ : ∀ j : Fin c, Phi (J j) = J j)
    {D : Type*} [Group D] (piSC : H →* D)
    (hPiScalar : piSC (zDual : H) = 1)
    (FqBar : D →* D) (hCoverSquare : ∀ h : H, piSC (Fq h) = FqBar (piSC h))
    (x : ℕ) (F : D →* D) (sDual : D) :
    let a : ℕ := s ^ 2
    let kBar : MulAut D := MulAut.conj (piSC b)
    let r : ℕ := ((p ^ f - 1) / 2) % 2
    let S : H := T * (List.ofFn R).prod
    let F0Bar : D →* D := (kBar ^ (a * r)).toMonoidHom.comp FqBar
    let FxBar : D →* D := (kBar ^ x).toMonoidHom.comp F0Bar
    ∀ (hProjection : piSC S = sDual) (hActualF : F = FxBar),
      FxBar (piSC S) = piSC S ∧ F sDual = sDual := by
  intro a kBar r S F0Bar FxBar hProjection hActualF
  have hReflection := OddDOriginalY0ReflectionFactorActionsR66.original_reflection_factor_actions
    (K := K) (A := A) (H := H)
    p f ζ hζ hq cliff hCliff zDual hScalar s b uPlus u0 hB
    hPlusSquare hZeroSquare hPlusZero Fq Phi hIntertwine hCoefficients
    hFPlus hFFirst tail T hT hPlusTail hZeroTail hFTail c E J R hFactor
    hPlusE hZeroE hPlusJ hZeroJ hFE hFJ
  have hCoverConj (h : H) : piSC ((MulAut.conj b) h) = kBar (piSC h) := by
    simp only [kBar, MulAut.conj_apply, map_mul, map_inv]
  have hKT : kBar (piSC T) = piSC T := by
    calc
      kBar (piSC T) = piSC ((MulAut.conj b) T) := (hCoverConj T).symm
      _ = piSC ((zDual : H) * T) := congrArg piSC hReflection.2.1
      _ = piSC T := by rw [map_mul, hPiScalar, one_mul]
  have hKR : ∀ j : Fin c, kBar (piSC (R j)) = piSC (R j) := by
    intro j
    exact (hCoverConj (R j)).symm.trans (congrArg piSC (hReflection.2.2.1 j))
  have hQT : FqBar (piSC T) = piSC T :=
    (hCoverSquare T).symm.trans (congrArg piSC hReflection.2.2.2.1)
  have hQR : ∀ j : Fin c, FqBar (piSC (R j)) = piSC (R j) := by
    intro j
    calc
      FqBar (piSC (R j)) = piSC (Fq (R j)) := (hCoverSquare (R j)).symm
      _ = piSC ((zDual : H) ^ ((((p ^ f) * (p ^ f) - 1) / 8) % 2) * R j) :=
        congrArg piSC (hReflection.2.2.2.2.1 j)
      _ = piSC (R j) := by rw [map_mul, map_pow, hPiScalar, one_pow, one_mul]
  have hProduct (m : D →* D) (ht : m (piSC T) = piSC T)
      (hr : ∀ j : Fin c, m (piSC (R j)) = piSC (R j)) :
      m (piSC S) = piSC S := by
    have hList : (List.ofFn R).map (fun h => m (piSC h)) =
        (List.ofFn R).map piSC := by
      apply List.map_congr_left
      intro h hh
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hh
      exact hr j
    change m (piSC (T * (List.ofFn R).prod)) = piSC (T * (List.ofFn R).prod)
    simp only [map_mul, map_list_prod, List.map_map, Function.comp_def]
    rw [ht, hList]
  have hKProduct : kBar (piSC S) = piSC S := hProduct kBar.toMonoidHom hKT hKR
  have hQProduct : FqBar (piSC S) = piSC S := hProduct FqBar hQT hQR
  have hPower : ∀ n : ℕ, (kBar ^ n) (piSC S) = piSC S := by
    intro n
    induction n with
    | zero => rw [pow_zero, MulAut.one_apply]
    | succ n ih => rw [pow_succ, MulAut.mul_apply, hKProduct, ih]
  have hF0 : F0Bar (piSC S) = piSC S := by
    change (kBar ^ (a * r)) (FqBar (piSC S)) = piSC S
    rw [hQProduct, hPower]
  have hFx : FxBar (piSC S) = piSC S := by
    change (kBar ^ x) (F0Bar (piSC S)) = piSC S
    rw [hF0, hPower]
  refine ⟨hFx, ?_⟩
  rw [hActualF, ← hProjection]
  exact hFx

end Feit.OddDOriginalY0PositiveCoverR66
