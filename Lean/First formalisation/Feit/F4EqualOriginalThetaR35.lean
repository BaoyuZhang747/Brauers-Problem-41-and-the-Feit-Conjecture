import Feit.LinearCharacters
import Feit.CharacterTypes
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Tactic.Group

/-! The same original F4 torus character from equivariant finite torus duality.
Only the positive delta restriction to the chosen torus is used; the exceptional
gamma need not stabilize that torus. Order, positive delta fixedness and the
third-cyclotomic field bound are deductions for one literal dual character. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4EqualOriginalThetaR35

/-- The actual Lang conjugate is delta-stable and still contains the same s. -/
theorem lang_torus_stable_and_contains {D : Type*} [Group D]
    (delta : MulAut D) (T0 : Subgroup D) (n g s : D)
    (hT0 : ∀ x, delta x ∈ T0 ↔ x ∈ T0) (hn : n ∈ Subgroup.normalizer (T0 : Set D))
    (hLang : g⁻¹ * delta g = n) (hs : s ∈ T0) (hgs : Commute g s) :
    s ∈ T0.map (MulAut.conj g).toMonoidHom ∧
      ∀ x, delta x ∈ T0.map (MulAut.conj g).toMonoidHom ↔
        x ∈ T0.map (MulAut.conj g).toMonoidHom := by
  have hg : delta g = g * n := by
    calc
      delta g = g * (g⁻¹ * delta g) := by group
      _ = g * n := by rw [hLang]
  refine ⟨?_, ?_⟩
  · refine Subgroup.mem_map.mpr ⟨s, hs, ?_⟩
    change g * s * g⁻¹ = s
    rw [hgs.eq]
    group
  · intro x
    rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv]
    change g⁻¹ * delta x * g ∈ T0 ↔ g⁻¹ * x * g ∈ T0
    have hcoord : g⁻¹ * delta x * g = n * delta (g⁻¹ * x * g) * n⁻¹ := by
      rw [map_mul, map_mul, map_inv, hg]
      group
    rw [hcoord, ← Subgroup.mem_normalizer_iff.mp hn, hT0]

private theorem fixed_by_power {D : Type*} [Group D]
    (gamma : MulAut D) (s : D) (hs : gamma s = s) (d : ℕ) :
    (gamma ^ d) s = s := by
  induction d with
  | zero => rfl
  | succ d ih => rw [pow_succ', MulAut.mul_apply, ih, hs]

/-- Universal duality covariance yields the same original order-three line
and its actual degree-one irreducible character, with no fixedness oracle. -/
theorem original_theta_data
    {T Tstar D : Type*} [Group T] [Group Tstar] [Group D]
    (gamma : MulAut D) (d : ℕ) (delta : MulAut T) (deltaStar : MulAut Tstar)
    (iota : Tstar →* D) (hiota : Function.Injective iota)
    (hdelta : ∀ a, iota (deltaStar a) = (gamma ^ d) (iota a))
    (duality : Tstar ≃* (T →* ℂˣ))
    (hduality : ∀ a t, duality (deltaStar a) t = duality a (delta t))
    (s : Tstar) (hfixed : gamma (iota s) = iota s) (horder : orderOf (iota s) = 3) :
    let lam := duality s
    let theta := Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter lam)
    orderOf lam = 3 ∧ (∀ t, lam (delta t) = lam t) ∧
      theta.degree = 1 ∧ theta.field ≤ cyclotomicField 3 ∧
      ∀ t, theta (delta t) = theta t := by
  dsimp only
  have hs : deltaStar s = s := hiota (by
    rw [hdelta]
    exact fixed_by_power gamma (iota s) hfixed d)
  let dualHom : Tstar →* (T →* ℂˣ) := MonoidHom.mk' (fun a => duality a) (by
    intro a b
    apply MonoidHom.ext
    intro t
    change duality (a*b) t = duality a t * duality b t
    exact congrArg (fun z : T →* ℂˣ => z t) (duality.map_mul a b))
  have ho : orderOf (duality s) = 3 :=
    (orderOf_injective dualHom (by intro a b h; exact duality.injective h) s).trans
      ((orderOf_injective iota hiota s).symm.trans horder)
  have hinv (t : T) : duality s (delta t) = duality s t := by
    rw [← hduality, hs]
  have hc : (duality s) ^ 3 = 1 := by
    rw [← ho]
    exact pow_orderOf_eq_one _
  have hvalue (t : T) : (duality s t : ℂ) ^ 3 = 1 := by
    have h := DFunLike.congr_fun hc t
    change (duality s t) ^ 3 = 1 at h
    exact congrArg (fun z : ℂˣ => (z : ℂ)) h
  refine ⟨ho, hinv, ?_, ?_, ?_⟩
  · rw [Irr.degree_ofOrdinary, OrdinaryIrreducibleCharacter.ofLinearCharacter_degree]
  · apply characterField_le_iff.mpr
    intro t
    change (OrdinaryIrreducibleCharacter.ofLinearCharacter (duality s)).character t ∈ _
    rw [OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
    exact mem_cyclotomicField_of_pow_eq_one (hvalue t)
  · intro t
    change (OrdinaryIrreducibleCharacter.ofLinearCharacter (duality s)).character (delta t) =
      (OrdinaryIrreducibleCharacter.ofLinearCharacter (duality s)).character t
    simp only [OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
    exact congrArg (fun z : ℂˣ => (z : ℂ)) (hinv t)

end Feit.F4EqualOriginalThetaR35
