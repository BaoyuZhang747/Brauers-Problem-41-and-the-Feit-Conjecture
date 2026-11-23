import Feit.E6ZeroRationalUpperR54

/-! The specific neutral simply-connected parameter, not an arbitrary lift.
The three original cocharacters are evaluated at the same zeta3,zeta3,zeta6.
Their sixth powers follow from the actual root laws. The SAME Lang conjugate
and central cube-root twist then retain sixth power one. This supplies only
the order and prime-to-order prerequisite of CE; the actual cocharacter map,
neutral rational class, SAME rho/series occurrence and CE applicability remain
original internal data. No arbitrary order-three adjoint lift is used. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroNeutralParameterOrderR56

/-- Literal coordinates from the original simply-connected cocharacters. -/
def neutralCocharacter (k : Fin 3) : Fin 6 → ℤ :=
  if k = 0 then ![2, 3, 4, 6, 4, 2]
  else if k = 1 then ![2, 2, 3, 4, 3, 2]
  else ![4, 6, 8, 11, 8, 4]

/-- Evaluate those cocharacters at the original roots, before Lang conjugation. -/
def neutralLift {U G : Type*} [Group U] [Group G]
    (evaluate : (Fin 6 → ℤ) → U →* G) (zeta3 zeta6 : U) (k : Fin 3) : G :=
  if k = 0 then evaluate (neutralCocharacter k) zeta3
  else if k = 1 then evaluate (neutralCocharacter k) zeta3
  else evaluate (neutralCocharacter k) zeta6

/-- The actual root laws derive sixth power for each specific neutral lift. -/
theorem neutralLift_six {U G : Type*} [Group U] [Group G]
    (evaluate : (Fin 6 → ℤ) → U →* G) (zeta3 zeta6 : U)
    (h3 : zeta3 ^ 3 = 1) (h6 : zeta6 ^ 6 = 1) (k : Fin 3) :
    neutralLift evaluate zeta3 zeta6 k ^ 6 = 1 := by
  have h36 : zeta3 ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, h3, one_pow]
  unfold neutralLift
  split_ifs <;> rw [← map_pow] <;> simp only [h36, h6, map_one]

/-- Preserve SAME parameter under the selected Lang conjugation and central twist. -/
theorem same_parameter_six {U G : Type*} [Group U] [Group G]
    (evaluate : (Fin 6 → ℤ) → U →* G) (zeta3 zeta6 : U)
    (h3 : zeta3 ^ 3 = 1) (h6 : zeta6 ^ 6 = 1) (k : Fin 3)
    (b z s : G) (hz : z ∈ Subgroup.center G) (hz3 : z ^ 3 = 1)
    (hs : s = (MulAut.conj b) (neutralLift evaluate zeta3 zeta6 k) * z) :
    s ^ 6 = 1 := by
  have hz6 : z ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, hz3, one_pow]
  have hc : Commute ((MulAut.conj b) (neutralLift evaluate zeta3 zeta6 k)) z :=
    Subgroup.mem_center_iff.mp hz _
  rw [hs, hc.mul_pow, ← map_pow,
    neutralLift_six evaluate zeta3 zeta6 h3 h6 k, map_one, hz6, one_mul]

/-- Exact order-six and prime-to-order prerequisites for the SAME series parameter. -/
theorem same_parameter_order_and_prime_to {U G : Type*} [Group U] [Group G]
    (evaluate : (Fin 6 → ℤ) → U →* G) (zeta3 zeta6 : U)
    (h3 : zeta3 ^ 3 = 1) (h6 : zeta6 ^ 6 = 1) (k : Fin 3)
    (b z s : G) (hz : z ∈ Subgroup.center G) (hz3 : z ^ 3 = 1)
    (hs : s = (MulAut.conj b) (neutralLift evaluate zeta3 zeta6 k) * z) :
    orderOf s ∣ 6 ∧ ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ell ≠ 3 →
      Nat.Coprime ell (orderOf s) := by
  have hd : orderOf s ∣ 6 := orderOf_dvd_of_pow_eq_one
    (same_parameter_six evaluate zeta3 zeta6 h3 h6 k b z s hz hz3 hs)
  refine ⟨hd, ?_⟩
  intro ell hell htwo hthree
  have hcop : Nat.Coprime ell 6 := by
    change Nat.Coprime ell (2 * 3)
    exact Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.coprime_primes hell Nat.prime_two).mpr htwo,
       (Nat.coprime_primes hell Nat.prime_three).mpr hthree⟩
  exact hcop.of_dvd_right hd

end Feit.E6ZeroNeutralParameterOrderR56
