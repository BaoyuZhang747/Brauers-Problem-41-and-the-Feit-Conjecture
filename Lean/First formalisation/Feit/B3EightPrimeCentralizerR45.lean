import Feit.ElementOrders
import Feit.B3UnitaryEightMinusPlaneR43
import Mathlib.Algebra.CharP.Frobenius

/-! Original U4 centralizer elimination. A prime-order element has trivial
image in the actual characteristic-p field torus; an injective two-block
restriction therefore retains its prime order on the three-space. The
nonscalar torus/O2 cardinalities 2(q-1),2(q+1) exclude that order. A scalar
residual block with determinant1 and eighth power1 is the identity.
The actual spectral decomposition and its complete nonscalar cases remain
explicit structural applications, not a supplied no-order8p conclusion. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3EightPrimeCentralizerR45

variable {G C R K : Type*} [Group G] [Group C] [Group R] [Field K]

theorem commuting_exact_parts [Finite G] (g : G) (p : ℕ)
    (h8p : 8 * p ∣ orderOf g) :
    ∃ s u : G, orderOf s = 8 ∧ orderOf u = p ∧ Commute s u := by
  refine ⟨g ^ (orderOf g / 8), g ^ (orderOf g / p), ?_, ?_, ?_⟩
  · exact orderOf_power_divisor g ((dvd_mul_right 8 p).trans h8p)
  · exact orderOf_power_divisor g ((dvd_mul_left p 8).trans h8p)
  · exact (Commute.refl g).pow_pow _ _

theorem units_prime_power_eq_one (p : ℕ) (hp : p.Prime) [CharP K p]
    (a : Kˣ) (ha : a ^ p = 1) : a = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  apply Units.ext
  apply (frobenius K p).injective
  change (a : K) ^ p = (1 : K) ^ p
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, one_pow] using
    congrArg (fun b : Kˣ => (b : K)) ha

theorem residual_prime_order (p : ℕ) (hp : p.Prime) [CharP K p]
    (left : C →* Kˣ) (right : C →* R)
    (hinj : Function.Injective (left.prod right))
    (u : C) (hu : orderOf u = p) : orderOf (right u) = p := by
  have hleft : left u = 1 := units_prime_power_eq_one p hp (left u) (by
    rw [← map_pow, ← hu, pow_orderOf_eq_one, map_one])
  have hright : right u ≠ 1 := by
    intro h
    have he : u = 1 := hinj (by
      apply Prod.ext <;> simp only [MonoidHom.prod_apply, map_one, Prod.fst_one,
        Prod.snd_one, hleft, h])
    have hone : p = 1 := hu.symm.trans (he ▸ orderOf_one)
    exact hp.ne_one hone
  have hdiv : orderOf (right u) ∣ p := hu ▸ orderOf_map_dvd right u
  rcases (Nat.dvd_prime hp).mp hdiv with he | he
  · exact False.elim (hright (orderOf_eq_one_iff.mp he))
  · exact he

theorem prime_not_dvd_plane_orders (p q : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hq : 0 < q) (hpq : p ∣ q) :
    ¬ p ∣ 2 * (q - 1) ∧ ¬ p ∣ 2 * (q + 1) := by
  have htwo : ¬ p ∣ 2 := by
    intro h
    rcases (Nat.dvd_prime Nat.prime_two).mp h with h | h
    · exact hp.ne_one h
    · exact hp2 h
  have hm : ¬ p ∣ q - 1 := by
    intro h
    have h1 : p ∣ 1 := by
      have hd := Nat.dvd_sub hpq h
      simpa only [show q - (q - 1) = 1 by omega] using hd
    exact hp.not_dvd_one h1
  have ha : ¬ p ∣ q + 1 := by
    intro h
    have h1 : p ∣ 1 := by simpa using Nat.dvd_sub h hpq
    exact hp.not_dvd_one h1
  exact ⟨hp.not_dvd_mul htwo hm, hp.not_dvd_mul htwo ha⟩

theorem not_prime_order_in_plane_model {H : Type*} [Group H]
    (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hq : 0 < q) (hpq : p ∣ q)
    (hcard : Nat.card H ∣ 2 * (q - 1) ∨ Nat.card H ∣ 2 * (q + 1))
    (u : H) : orderOf u ≠ p := by
  intro hu
  have hdiv : p ∣ Nat.card H := hu ▸ orderOf_dvd_natCard u
  have h := prime_not_dvd_plane_orders p q hp hp2 hq hpq
  rcases hcard with hm | ha
  · exact h.1 (hdiv.trans hm)
  · exact h.2 (hdiv.trans ha)

/-- The remaining scalar cannot be a nontrivial scalar cube root: its
actual eighth-power condition and determinant are coprime constraints. -/
theorem scalar_residual_eq_one (scalar : Kˣ →* R)
    (hinj : Function.Injective scalar) (det : R →* Kˣ)
    (hdetScalar : ∀ a, det (scalar a) = a ^ 3)
    (r : R) (hr8 : r ^ 8 = 1) (hdet : det r = 1)
    (hscalar : ∃ a, r = scalar a) : r = 1 := by
  obtain ⟨a, rfl⟩ := hscalar
  have ha8 : a ^ 8 = 1 := hinj (by simpa only [map_pow, map_one] using hr8)
  have ha3 : a ^ 3 = 1 := (hdetScalar a).symm.trans hdet
  have ha9 : a ^ 9 = 1 := by
    calc
      a ^ 9 = (a ^ 3) ^ 3 := by rw [← pow_mul]
      _ = 1 := by rw [ha3, one_pow]
  have ha : a = 1 := by simpa only [pow_succ, ha8, one_mul] using ha9
  rw [ha, map_one]

/-- The exact residual spectral alternatives are consumed for the SAME
three-space element. The second alternative is raw centralizer geometry,
inside the actual determinant-one isometry subgroup SO, with literal
plane-model size; it does not assert prime-order exclusion. R may be the
full three-space matrix group, so scalar is defined on all K-units. -/
theorem residual_identity_of_spectrum [Finite R]
    (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hq : 0 < q) (hpq : p ∣ q)
    (scalar : Kˣ →* R) (hinj : Function.Injective scalar) (det : R →* Kˣ)
    (hdetScalar : ∀ a, det (scalar a) = a ^ 3)
    (r u : R) (hr8 : r ^ 8 = 1) (hdet : det r = 1)
    (hcomm : Commute r u) (hu : orderOf u = p)
    (SO : Subgroup R) (huSO : u ∈ SO)
    (hspectrum : (∃ a, r = scalar a) ∨
      (Nat.card ((SO ⊓ Subgroup.centralizer ({r} : Set R)) : Subgroup R) ∣ 2 * (q - 1) ∨
       Nat.card ((SO ⊓ Subgroup.centralizer ({r} : Set R)) : Subgroup R) ∣ 2 * (q + 1))) : r = 1 := by
  rcases hspectrum with hs | hs
  · exact scalar_residual_eq_one scalar hinj det hdetScalar r hr8 hdet hs
  · let C := SO ⊓ Subgroup.centralizer ({r} : Set R)
    let uC : C := ⟨u, huSO, Subgroup.mem_centralizer_singleton_iff.mpr hcomm.eq.symm⟩
    have horder : orderOf uC = p := by
      rw [← hu]
      exact (orderOf_injective C.subtype
        Subtype.val_injective uC).symm
    exact False.elim (not_prime_order_in_plane_model p q hp hp2 hq hpq hs uC horder)

end Feit.B3EightPrimeCentralizerR45
