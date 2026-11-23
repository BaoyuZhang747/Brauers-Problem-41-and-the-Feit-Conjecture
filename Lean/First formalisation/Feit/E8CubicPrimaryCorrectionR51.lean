import Feit.ScalarCocyclePrimaryCRT
import Feit.ExtensionGaloisCocycle

/-! The finite CRT step of the original cubic normalization. Each
prime-to-three component is corrected using its actual invertible
displacement. The three-component needs no coboundary condition. One correction is
chosen before all coefficient automorphisms, and its residual is killed
by the actual three-part of the quotient order. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicPrimaryCorrectionR51

open ScalarCocycle ExtensionGaloisCocycle

theorem exists_three_primary_correction
    {Gamma : Type*} [CommGroup Gamma] {n : ℕ} (hn : n ≠ 0)
    (u : Gamma →* (ZMod n)ˣ) (a : Gamma → ZMod n) (ha : IsCocycle u a)
    (hunit : ∀ p : n.primeFactors, (p : ℕ) ≠ 3 → ∃ delta : Gamma,
      IsUnit (primaryReduction n p (u delta : ZMod n) - 1)) :
    ∃ c : ZMod n, ∀ sigma,
      (3 ^ n.factorization 3 : ℕ) *
        (a sigma - ((u sigma : ZMod n) - 1) * c) = 0 := by
  classical
  have hcomponent (p : n.primeFactors) :
      ∃ c : ZMod ((p : ℕ) ^ n.factorization p),
        ∀ sigma, (p : ℕ) ≠ 3 →
          primaryReduction n p (a sigma) =
            (primaryReduction n p (u sigma : ZMod n) - 1) * c := by
    by_cases hp : (p : ℕ) = 3
    · exact ⟨0, fun _ h => (h hp).elim⟩
    · obtain ⟨delta, hdelta⟩ := hunit p hp
      obtain ⟨c, hc, _⟩ := exists_unique_coboundary
        (mapAction (primaryReduction n p) u) ((primaryReduction n p) ∘ a)
        (map_isCocycle (primaryReduction n p) u a ha) delta hdelta
      exact ⟨c, fun sigma _ => hc sigma⟩
  choose cp hcp using hcomponent
  let c : ZMod n := (ZMod.equivPi n hn).symm cp
  have hcoordinate (p : n.primeFactors) : primaryReduction n p c = cp p := by
    rw [← equivPi_apply_eq_primaryReduction hn]
    exact congrFun ((ZMod.equivPi n hn).apply_symm_apply cp) p
  refine ⟨c, fun sigma => ?_⟩
  apply (ZMod.equivPi n hn).injective
  funext p
  rw [equivPi_apply_eq_primaryReduction hn, equivPi_apply_eq_primaryReduction hn]
  rw [map_mul, map_sub, map_mul, map_sub, map_one, map_zero, hcoordinate]
  by_cases hp : (p : ℕ) = 3
  · have hzero : primaryReduction n p ((3 ^ n.factorization 3 : ℕ) : ZMod n) = 0 := by
      rw [map_natCast]
      have hpower : 3 ^ n.factorization 3 = (p : ℕ) ^ n.factorization p := by rw [hp]
      rw [hpower]
      exact ZMod.natCast_self _
    rw [hzero, zero_mul]
  · rw [hcp p sigma hp, sub_self, mul_zero]

/-- The correction is a literal inverse twist of the given torsor point;
its residual displacement has three-power order. -/
theorem exists_three_primary_twist
    {Gamma L T : Type*} [CommGroup Gamma] [CommGroup L] [Torsor L T]
    {n : ℕ} (hn : n ≠ 0)
    (u : Gamma →* MulAut L) (v : Gamma →* Equiv.Perm T)
    (e : L ≃* Multiplicative (ZMod n)) (w : Gamma →* (ZMod n)ˣ)
    (h : Compatible u v)
    (he : ∀ sigma l, (e (u sigma l)).toAdd =
      (w sigma : ZMod n) * (e l).toAdd)
    (hunit : ∀ p : n.primeFactors, (p : ℕ) ≠ 3 → ∃ delta : Gamma,
      IsUnit (primaryReduction n p (w delta : ZMod n) - 1))
    (x : T) :
    ∃ l : L, ∀ sigma,
      displacement v (l⁻¹ • x) sigma ^ (3 ^ n.factorization 3) = 1 := by
  obtain ⟨c, hc⟩ := exists_three_primary_correction hn w
    (scalarDisplacement v e x) (scalarDisplacement_cocycle u v e w h he x) hunit
  let l : L := e.symm (Multiplicative.ofAdd c)
  have hcoordinate : (e l).toAdd = c := by
    simp only [l, e.apply_symm_apply]
    rfl
  refine ⟨l, fun sigma => ?_⟩
  apply e.injective
  rw [map_pow, map_one]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow]
  change (3 ^ n.factorization 3 : ℕ) •
    (e (displacement v (l⁻¹ • x) sigma)).toAdd = 0
  have hdisp : (e (displacement v (l⁻¹ • x) sigma)).toAdd =
      scalarDisplacement v e x sigma - ((w sigma : ZMod n) - 1) * c := by
    rw [displacement_twist u v h, e.map_mul, e.map_mul]
    change (e (u sigma l⁻¹)).toAdd + (e (displacement v x sigma)).toAdd +
      (e ((l⁻¹)⁻¹)).toAdd = _
    rw [he, inv_inv, e.map_inv]
    change (w sigma : ZMod n) * -(e l).toAdd +
      scalarDisplacement v e x sigma + (e l).toAdd = _
    rw [hcoordinate]
    ring
  rw [nsmul_eq_mul, hdisp]
  exact hc sigma

end Feit.E8CubicPrimaryCorrectionR51
