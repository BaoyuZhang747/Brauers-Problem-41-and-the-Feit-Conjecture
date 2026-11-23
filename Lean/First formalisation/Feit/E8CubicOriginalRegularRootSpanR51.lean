import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.OrderOfElement

/-! Original Step1 of the order-thirty exclusion. After the actual rational
lattice is identified with Q[zeta_30], the SAME invariant root span is zero
or full. The full case contradicts the actual prime-order element in its
centralizer's centre and the published rank-eight centre-factor bounds.
No regularity or desired torus cardinality is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalRegularRootSpanR51

theorem original_root_span_dichotomy
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {30} ℚ K]
    (zeta : K) (hzeta : IsPrimitiveRoot zeta 30)
    (U : Submodule ℚ K) (hstable : ∀ x ∈ U, zeta * x ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases hU : U = ⊥
  · exact Or.inl hU
  right
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  let S : Submodule ℚ K := U.comap (LinearMap.mulRight ℚ u)
  have hp (n : ℕ) : zeta ^ n * u ∈ U := by
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact hstable _ ih
  have hS : S = ⊤ := by
    apply top_unique
    rw [← (hzeta.powerBasis ℚ).basis.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (hzeta.powerBasis ℚ).basis i * u ∈ U
    rw [PowerBasis.basis_eq_pow, IsPrimitiveRoot.powerBasis_gen]
    exact hp i.val
  apply top_unique
  intro x _
  have hx : x / u ∈ S := by rw [hS]; trivial
  change x / u * u ∈ U at hx
  simpa only [div_mul_cancel₀ x hu0] using hx

/-- The element is central in its actual centralizer, so its order divides
the order of that centre. This also works with `Nat.card` before finiteness
is supplied by the full-root-span branch. -/
theorem original_order_dvd_centralizer_center
    {G : Type*} [Group G] (y : G) :
    orderOf y ∣ Nat.card (Subgroup.center (Subgroup.centralizer ({y} : Set G))) := by
  let C := Subgroup.centralizer ({y} : Set G)
  let yc : C := ⟨y, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  have hyc : yc ∈ Subgroup.center C := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply Subtype.ext
    exact Subgroup.mem_centralizer_singleton_iff.mp g.property
  have hd := (Subgroup.center C).orderOf_dvd_natCard hyc
  simpa only [yc, Subgroup.orderOf_mk] using hd

theorem original_rank_eight_center_prime_bound
    {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ s, 0 < d i ∧ d i ≤ 9)
    (ell : ℕ) (hell : ell.Prime) (hdiv : ell ∣ ∏ i ∈ s, d i) : ell ≤ 9 := by
  obtain ⟨i, hi, hdi⟩ := (hell.prime.dvd_finsetProd_iff d).mp hdiv
  exact (Nat.le_of_dvd (hd i hi).1 hdi).trans (hd i hi).2

/-- Universal root/centralizer and centre-isogeny data are specialized to
the SAME selected y, T and root span U. The prime bound rules out full U;
the zero-root centralizer clause then identifies the actual torus. -/
theorem original_regular_centralizer
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {30} ℚ K]
    (zeta : K) (hzeta : IsPrimitiveRoot zeta 30)
    (U : Submodule ℚ K) (hstable : ∀ x ∈ U, zeta * x ∈ U)
    {G : Type*} [Group G] (y : G) (T : Subgroup G)
    (ell : ℕ) (hell : ell.Prime) (hell31 : 31 ≤ ell) (horder : orderOf y = ell)
    {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ s, 0 < d i ∧ d i ≤ 9)
    (hfull : U = ⊤ →
      Nat.card (Subgroup.center (Subgroup.centralizer ({y} : Set G))) ∣ ∏ i ∈ s, d i)
    (hzero : U = ⊥ → Subgroup.centralizer ({y} : Set G) = T) :
    U = ⊥ ∧ Subgroup.centralizer ({y} : Set G) = T := by
  have hbot : U = ⊥ := by
    rcases original_root_span_dichotomy zeta hzeta U hstable with h | h
    · exact h
    · have hy := original_order_dvd_centralizer_center y
      rw [horder] at hy
      have hbound := original_rank_eight_center_prime_bound s d hd ell hell
        (hy.trans (hfull h))
      omega
  exact ⟨hbot, hzero hbot⟩

theorem original_commuting_and_power_in_torus
    {G : Type*} [Group G] (y : G) (T : Subgroup G)
    (hcentralizer : Subgroup.centralizer ({y} : Set G) = T) :
    (∀ x : G, Commute x y → x ∈ T) ∧
      (∀ (x : G) (n : ℕ), x ^ n = y → x ∈ T) := by
  have hmem (x : G) (hxy : Commute x y) : x ∈ T := by
    rw [← hcentralizer]
    exact Subgroup.mem_centralizer_singleton_iff.mpr hxy.eq
  refine ⟨hmem, ?_⟩
  intro x n hpow
  apply hmem
  rw [← hpow]
  exact Commute.self_pow x n

end Feit.E8CubicOriginalRegularRootSpanR51
