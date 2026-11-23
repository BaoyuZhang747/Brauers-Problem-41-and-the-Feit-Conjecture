import Feit.BoundedOrbitFixedPointSumR3
import Mathlib.Data.Nat.Prime.Basic

/-! The actual quotient map from square-permutation orbits to permutation
orbits. Its fiber consists of the classes of x and f x; these classes coincide
exactly when the original minimal period is odd. Degrees are literal periods.
No finite-cycle splitting or representative model is supplied as an input. -/

noncomputable section
open scoped Classical
namespace Feit.PermutationSquareOrbitsR6
open Function BoundedPermutationOrbitsR3

variable {X : Type*} (f : Equiv.Perm X)

def fold : Orbits (f^2) → Orbits f :=
  Quotient.map id (fun _ _ h => h.of_pow)

@[simp] theorem fold_mk (x : X) : fold f (Quotient.mk _ x)=Quotient.mk _ x := rfl

theorem square_sameCycle_cases (x y : X) (h : f.SameCycle x y) :
    (f^2).SameCycle x y ∨ (f^2).SameCycle (f x) y := by
  obtain ⟨z,rfl⟩ := h
  have hz := Int.emod_two_eq_zero_or_one z
  rcases hz with hz|hz
  · left
    refine ⟨z/2,?_⟩
    have he : (2:ℤ)*(z/2)=z := by omega
    rw [← zpow_natCast f 2,← zpow_mul]
    change (f^((2:ℤ)*(z/2))) x=(f^z) x
    rw [he]
  · right
    refine ⟨z/2,?_⟩
    have he : (2:ℤ)*(z/2)+1=z := by omega
    rw [← zpow_natCast f 2,← zpow_mul]
    change (f^((2:ℤ)*(z/2)) * f) x=(f^z) x
    have hp : f^((2:ℤ)*(z/2))*f=f^z := by
      calc
        _ = f^((2:ℤ)*(z/2))*f^(1:ℤ) := by rw [zpow_one]
        _ = f^((2:ℤ)*(z/2)+1) := (zpow_add f _ _).symm
        _ = f^z := by rw [he]
    exact congrArg (fun g : Equiv.Perm X => g x) hp

theorem fiber_iff (x : X) (o : Orbits (f^2)) :
    fold f o=Quotient.mk _ x ↔
      o=Quotient.mk _ x ∨ o=Quotient.mk _ (f x) := by
  induction o using Quotient.inductionOn with
  | h y =>
    constructor
    · intro he
      have hc : f.SameCycle x y := (Quotient.exact he).symm
      rcases square_sameCycle_cases f x y hc with h|h
      · exact Or.inl (Quotient.sound h.symm)
      · exact Or.inr (Quotient.sound h.symm)
    · rintro (he|he)
      · exact congrArg (fold f) he
      · exact (congrArg (fold f) he).trans
          (Quotient.sound ((Equiv.Perm.SameCycle.rfl : f.SameCycle x x).apply_left))

theorem adjacent_sameCycle_iff_odd (x : X) :
    (f^2).SameCycle x (f x) ↔ Odd (minimalPeriod f x) := by
  constructor
  · rintro ⟨z,hz⟩
    have hfix : (f^(2*z-1)) x=x := by
      have he := congrArg f.symm hz
      rw [← zpow_natCast f 2,← zpow_mul] at he
      simp only [Equiv.symm_apply_apply] at he
      change (f⁻¹ * f^(2*z)) x=x at he
      have hp : f^(2*z-1)=f⁻¹ * f^(2*z) := by
        rw [show 2*z-1=(-1:ℤ)+2*z by ring,zpow_add,zpow_neg_one]
      rw [hp]
      exact he
    have hd : (minimalPeriod f x : ℤ) ∣ 2*z-1 :=
      (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := f) (b := x) (n := 2*z-1)).mp hfix
    by_contra hn
    have heven : Even (minimalPeriod f x) := Nat.not_odd_iff_even.mp hn
    have htwo : (2:ℤ) ∣ (minimalPeriod f x : ℤ) := by
      exact_mod_cast heven.two_dvd
    have hh := dvd_trans htwo hd
    omega
  · rintro ⟨k,hk⟩
    refine ⟨(k+1 : ℕ),?_⟩
    simp only [zpow_natCast,← pow_mul]
    have he : 2*(k+1)=minimalPeriod f x+1 := by omega
    rw [he,pow_succ']
    change f ((f^minimalPeriod f x) x)=f x
    congr 1
    exact (show f^[minimalPeriod f x] x=x from iterate_minimalPeriod)

theorem adjacent_orbits_eq_iff_odd (x : X) :
    (Quotient.mk _ x : Orbits (f^2))=Quotient.mk _ (f x) ↔ Odd (minimalPeriod f x) :=
  Quotient.eq.trans (adjacent_sameCycle_iff_odd f x)

theorem square_period (x : X) :
    minimalPeriod (f^2 : Equiv.Perm X) x=minimalPeriod f x / Nat.gcd (minimalPeriod f x) 2 := by
  simpa only [Equiv.Perm.coe_pow] using
    (minimalPeriod_iterate_eq_div_gcd (f := (f : X→X)) (x := x) (n := 2) (by decide))

theorem square_period_odd (x : X) (hodd : Odd (minimalPeriod f x)) :
    minimalPeriod (f^2 : Equiv.Perm X) x=minimalPeriod f x := by
  rw [square_period,(Nat.coprime_two_right.mpr hodd).gcd_eq_one,Nat.div_one]

theorem square_period_even (x : X) (heven : Even (minimalPeriod f x)) :
    minimalPeriod (f^2 : Equiv.Perm X) x=minimalPeriod f x/2 := by
  rw [square_period,Nat.gcd_eq_right heven.two_dvd]

theorem orbit_degree (o : Orbits (f^2)) :
    orbitDegree (f^2) o=orbitDegree f (fold f o)/Nat.gcd (orbitDegree f (fold f o)) 2 := by
  induction o using Quotient.inductionOn with
  | h x => exact square_period f x

def fiberPairEquiv (x : X) :
    {o : Orbits (f^2) // fold f o=Quotient.mk _ x} ≃
      ↥({Quotient.mk _ x,Quotient.mk _ (f x)} : Finset (Orbits (f^2))) :=
  Equiv.subtypeEquivRight (fun o => by simpa only [Finset.mem_insert,Finset.mem_singleton] using fiber_iff f x o)

theorem fiber_card_odd (x : X) (hodd : Odd (minimalPeriod f x)) :
    Nat.card {o : Orbits (f^2) // fold f o=Quotient.mk _ x}=1 := by
  rw [Nat.card_congr (fiberPairEquiv f x)]
  have he := (adjacent_orbits_eq_iff_odd f x).mpr hodd
  simp [he]

theorem fiber_card_even (x : X) (heven : Even (minimalPeriod f x)) :
    Nat.card {o : Orbits (f^2) // fold f o=Quotient.mk _ x}=2 := by
  rw [Nat.card_congr (fiberPairEquiv f x)]
  have hne : (Quotient.mk _ x : Orbits (f^2))≠Quotient.mk _ (f x) := by
    intro he
    have ho := (adjacent_orbits_eq_iff_odd f x).mp he
    exact (Nat.not_odd_iff_even.mpr heven) ho
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact Finset.card_pair hne

end Feit.PermutationSquareOrbitsR6
