import Feit.RationalMultiplicityOneExtensionR30
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Ring.Commute

/-! The manuscript's fixed nonzero quadratic torus character.
The three nonzero characters are the actual supplied injective family.
The exceptional fixed point follows from its square acting by cubing;
ordinary odd-power Frobenius fixes every quadratic character. -/
noncomputable section
namespace Feit.G2QuadraticTorusFixedCharacterR30

private theorem quadratic_pow_odd {H : Type*} [Monoid H]
    (x : H) (hx : x ^ 2 = 1) {n : ℕ} (hn : Odd n) : x ^ n = x := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_add, pow_mul, hx, one_pow, one_mul, pow_one]

theorem quadratic_values_rational {T : Type*} [Group T]
    (theta : T →* ℂˣ) (hsq : ∀ t, theta t ^ 2 = 1) (t : T) :
    ∃ c : ℚ, (theta t : ℂ) = (c : ℂ) := by
  have h := congrArg (fun z : ℂˣ => (z : ℂ)) (hsq t)
  change (theta t : ℂ) ^ 2 = 1 at h
  rcases sq_eq_one_iff.mp h with h | h
  · exact ⟨1, by simpa using h⟩
  · exact ⟨-1, by simpa using h⟩

theorem exceptional_exists_fixed {T : Type*} [Group T]
    (theta : Fin 3 → T →* ℂˣ) (hinj : Function.Injective theta)
    (hsq : ∀ i t, theta i t ^ 2 = 1)
    (tau : MulAut T) (a : Equiv.Perm (Fin 3))
    (hact : ∀ i t, theta (a i) t = theta i (tau t))
    (hsquare : ∀ t, tau (tau t) = t ^ 3) :
    ∃ i : Fin 3, ∀ t : T, theta i (tau t) = theta i t := by
  have haPoint (i : Fin 3) : a (a i) = i := by
    apply hinj
    apply MonoidHom.ext
    intro t
    calc
      theta (a (a i)) t = theta (a i) (tau t) := hact (a i) t
      _ = theta i (tau (tau t)) := hact i (tau t)
      _ = theta i (t ^ 3) := congrArg (theta i) (hsquare t)
      _ = theta i t := by
        rw [map_pow]
        exact quadratic_pow_odd (theta i t) (hsq i t) (by decide)
  have ha : a ^ (2 ^ 1) = 1 := by
    apply Equiv.ext
    intro i
    simpa only [pow_one, pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using haPoint i
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨i, hi⟩ := Equiv.Perm.exists_fixed_point_of_prime
    (p := 2) (n := 1) (α := Fin 3) (by decide) ha
  refine ⟨i, fun t => ?_⟩
  rw [← hact i t, hi]

theorem ordinary_fixed {T : Type*} [Group T]
    (theta : T →* ℂˣ) (hsq : ∀ t, theta t ^ 2 = 1)
    (tau : MulAut T) (p : ℕ) (hp : Odd p)
    (hpower : ∀ t, tau t = t ^ p) (t : T) :
    theta (tau t) = theta t := by
  rw [hpower, map_pow]
  exact quadratic_pow_odd (theta t) (hsq t) hp

end Feit.G2QuadraticTorusFixedCharacterR30
