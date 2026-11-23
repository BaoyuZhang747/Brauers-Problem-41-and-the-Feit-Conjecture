import Feit.ConductorWidthAveragingPrimary
import Feit.ConductorWidthFieldsDual
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Actual character combination for primary avoidance. Exponents given by
products of the other selected primes isolate each prime-order test. -/

noncomputable section
namespace Feit.ConductorWidth
open scoped BigOperators Classical

def primeComplement (P : Finset ℕ) (p : ℕ) : ℕ := ∏ q ∈ P.erase p, q

theorem primeComplement_coprime (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {p : ℕ} (hp : p ∈ P) : p.Coprime (primeComplement P p) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact (Nat.coprime_primes (hP p hp) (hP q (Finset.mem_erase.mp hq).2)).mpr
    (Ne.symm (Finset.mem_erase.mp hq).1)

theorem dvd_primeComplement (P : Finset ℕ) {p q : ℕ} (hp : p ∈ P) (hpq : p ≠ q) :
    p ∣ primeComplement P q :=
  Finset.dvd_prod_of_mem (fun r : ℕ => r) (Finset.mem_erase.mpr ⟨hpq, hp⟩)

theorem pow_primeComplement_eq_one {G : Type*} [Monoid G] (P : Finset ℕ)
    {p q : ℕ} (hp : p ∈ P) (hpq : p ≠ q) {g : G} (hg : g ^ p = 1) :
    g ^ primeComplement P q = 1 := by
  obtain ⟨a, ha⟩ := dvd_primeComplement P hp hpq
  rw [ha, pow_mul, hg, one_pow]

theorem mem_annihilator_zpowers {A : Type*} [Group A] (g : A) (η : A →* ℂˣ) :
    η ∈ annihilator (Subgroup.zpowers g) ↔ η g = 1 := by
  constructor
  · intro h
    exact h g (Subgroup.mem_zpowers g)
  · intro h x hx
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    simp [h]

/-- Prime-order tests can be treated independently and combined into the
same number of actual complex linear characters of the finite abelian group. -/
theorem prime_order_avoidance {T A : Type*} [CommGroup A] [Finite A]
    (s : Finset T) (p : T → ℕ) (g : T → A)
    (hprime : ∀ t ∈ s, (p t).Prime) (horder : ∀ t ∈ s, orderOf (g t) = p t)
    {n : ℕ} (hcount : ∀ q ∈ s.image p,
      (s.filter (fun t => p t = q)).card < geometricThreshold q n) :
    ∃ η : Fin n → A →* ℂˣ, ∀ t ∈ s, ∃ j : Fin n, η j (g t) ≠ 1 := by
  classical
  letI : Finite (A →* ℂˣ) := complexDual_finite
  let P := s.image p
  have hP (q : ℕ) (hq : q ∈ P) : q.Prime := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    exact hprime t ht
  have choices (q : P) : ∃ η : Fin n → A →* ℂˣ,
      ∀ t ∈ s, p t = q → ∃ j : Fin n, η j (g t) ≠ 1 := by
    obtain ⟨η, hη⟩ := cover_subgroups_of_index_ge_tuple q.val (hP q q.property).one_lt
      (s.filter (fun t => p t = q.val)) (fun t => annihilator (Subgroup.zpowers (g t)))
      (fun t ht => by
        rw [annihilator_index, Nat.card_zpowers, horder t (Finset.mem_filter.mp ht).1,
          (Finset.mem_filter.mp ht).2]) (hcount q q.property)
    refine ⟨η, ?_⟩
    intro t ht hq
    obtain ⟨j, hj⟩ := hη t (Finset.mem_filter.mpr ⟨ht, hq⟩)
    exact ⟨j, fun h => hj ((mem_annihilator_zpowers (g t) (η j)).2 h)⟩
  choose η hη using choices
  let combined (j : Fin n) : A →* ℂˣ := ∏ q : P, η q j ^ primeComplement P q
  refine ⟨combined, ?_⟩
  intro t ht
  let q₀ : P := ⟨p t, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩
  obtain ⟨j, hj⟩ := hη q₀ t ht rfl
  have hpow (θ : A →* ℂˣ) : θ (g t) ^ p t = 1 := by
    rw [← map_pow, ← horder t ht, pow_orderOf_eq_one, map_one]
  have heval : combined j (g t) = η q₀ j (g t) ^ primeComplement P (p t) := by
    dsimp only [combined]
    rw [MonoidHom.finsetProd_apply]
    apply Finset.prod_eq_single q₀
    · intro q _ hq
      rw [MonoidHom.pow_apply]
      apply pow_primeComplement_eq_one P q₀.property ?_ (hpow (η q j))
      intro heq
      exact hq (Subtype.ext heq.symm)
    · simp
  refine ⟨j, ?_⟩
  rw [heval]
  intro h
  exact hj ((pow_eq_one_iff_of_coprime (primeComplement_coprime P hP q₀.property)).mp
    ⟨hpow (η q₀ j), h⟩)

end Feit.ConductorWidth
