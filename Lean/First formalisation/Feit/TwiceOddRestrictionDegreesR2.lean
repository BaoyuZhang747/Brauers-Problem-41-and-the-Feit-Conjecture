import Feit.TwiceOddRestrictionScalarsR2
import Mathlib.GroupTheory.PGroup

/-! Actual restriction degrees and the twice-odd degree calculation.
The only published input is the universal ordinary degree-divides-order
theorem: Serre (1977), §6.5, Proposition 16, Corollary 2, printed p.52.
It is stated transparently and has no inhabitant here. Scalar inheritance,
nonlinearity, powers of two, the actual degree sum, and parity are proved. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.TwiceOddRestrictionDegreesR2
open OrdinaryVirtualExpansionR2 TwiceOddRestrictionScalarsR2

/-- The general published ordinary degree theorem, independent of the
twice-odd source hypotheses or its constituent-selection conclusion. -/
def OrdinaryDegreeDividesOrderInput : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (χ : Irr G), χ.degree ∣ Nat.card G

theorem degree_is_two_power (hdegree : OrdinaryDegreeDividesOrderInput)
    {P : Type} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (τ : Irr P) : ∃ k : ℕ, τ.degree = 2 ^ k := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  have hd := hdegree P τ
  rw [hn] at hd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨k, hk⟩

theorem nonlinear_degree_is_positive_two_power (hdegree : OrdinaryDegreeDividesOrderInput)
    {P : Type} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (τ : Irr P) (hτ : τ.degree ≠ 1) :
    ∃ k : ℕ, 0 < k ∧ τ.degree = 2 ^ k := by
  obtain ⟨k, hk⟩ := degree_is_two_power hdegree hP τ
  refine ⟨k, ?_, hk⟩
  by_contra h
  have : k = 0 := by omega
  exact hτ (by simpa [this] using hk)

theorem nonlinear_degree_eq_two_or_four_dvd (hdegree : OrdinaryDegreeDividesOrderInput)
    {P : Type} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (τ : Irr P) (hτ : τ.degree ≠ 1) :
    τ.degree = 2 ∨ 4 ∣ τ.degree := by
  obtain ⟨k, hk, he⟩ := nonlinear_degree_is_positive_two_power hdegree hP τ hτ
  by_cases hk1 : k = 1
  · left; simpa [hk1] using he
  · right
    rw [he]
    have h2 : 2 ≤ k := by omega
    exact show 2 ^ 2 ∣ 2 ^ k from pow_dvd_pow 2 h2

/-- A finite arithmetic calculation, retaining actual natural multiplicities. -/
theorem weighted_degree_decomposition {ι : Type*} (s : Finset ι)
    (n d : ι → ℕ) (hd : ∀ i ∈ s, d i = 2 ∨ 4 ∣ d i) :
    ∑ i ∈ s, n i * d i =
      2 * (∑ i ∈ s.filter (fun i => d i = 2), n i) +
      4 * (∑ i ∈ s, n i * (d i / 4)) := by
  have hterm (i : ι) (hi : i ∈ s) : n i * d i =
      2 * (if d i = 2 then n i else 0) + 4 * (n i * (d i / 4)) := by
    by_cases h2 : d i = 2
    · simp [h2, Nat.mul_comm]
    · have h4 := (hd i hi).resolve_left h2
      have he : 4 * (d i / 4) = d i := Nat.mul_div_cancel' h4
      simp only [if_neg h2, mul_zero, zero_add]
      calc
        _ = n i * (4 * (d i / 4)) := congrArg (fun x => n i * x) he.symm
        _ = _ := by ring
  calc
    _ = ∑ i ∈ s, (2 * (if d i = 2 then n i else 0) +
        4 * (n i * (d i / 4))) := Finset.sum_congr rfl hterm
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_filter]

theorem weighted_degree_two_odd {ι : Type*} (s : Finset ι)
    (n d : ι → ℕ) (hd : ∀ i ∈ s, d i = 2 ∨ 4 ∣ d i)
    (t : ℕ) (ht : Odd t) (hsum : ∑ i ∈ s, n i * d i = 2 * t) :
    Odd (∑ i ∈ s.filter (fun i => d i = 2), n i) := by
  have he := weighted_degree_decomposition s n d hd
  rw [hsum] at he
  rw [Nat.odd_iff] at ht ⊢
  omega

variable {P V : Type} [Group P] [Finite P] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (R : Representation ℂ P V)

/-- Evaluation of the constructed genuine character at the identity gives
the sum of the actual constituent degrees with their actual multiplicities. -/
theorem sum_multiplicity_degree :
    ∑ τ ∈ (character R).support, multiplicity R τ * τ.degree = Module.finrank ℂ V := by
  have he := congrFun (character_values R) 1
  simp only [VirtualCharacter.character, Finsupp.sum, Irr.apply_one,
    Representation.char_one, coefficient_eq_nat_multiplicity R] at he
  exact_mod_cast he

theorem degree_two_multiplicity_odd (hdegree : OrdinaryDegreeDividesOrderInput)
    (hP : IsPGroup 2 P)
    (z : P) (hz : R z = (-1 : ℂ) • (1 : Module.End ℂ V))
    (hderived : z ∈ commutator P) (s : ℕ) (hs : Odd s)
    (hsize : Module.finrank ℂ V = 2 * s) :
    Odd (∑ τ ∈ (character R).support.filter (fun τ => τ.degree = 2),
      ((character R) τ).toNat) := by
  refine weighted_degree_two_odd (character R).support (multiplicity R)
    (fun τ => τ.degree) ?_ s hs ?_
  · intro τ hτ
    exact nonlinear_degree_eq_two_or_four_dvd hdegree hP τ
      (constituent_nonlinear R τ (Finsupp.mem_support_iff.mp hτ) z hz hderived)
  · rw [sum_multiplicity_degree, hsize]

theorem faithful_restriction_degree_two_multiplicity_odd
    (hdegree : OrdinaryDegreeDividesOrderInput)
    {G : Type} [Group G] [Finite G] (S : Subgroup G) (ρ : Irr G)
    (hfaithful : Function.Injective ρ.realization.representation)
    (hcenter : Nat.card (Subgroup.center G) = 2)
    (z : Subgroup.center G) (hz : z ≠ 1) (hzS : z.val ∈ S)
    (hderived : (⟨z.val, hzS⟩ : S) ∈ commutator S)
    (hS : IsPGroup 2 S) (s : ℕ) (hs : Odd s) (hsize : ρ.degree = 2 * s) :
    Odd (∑ τ ∈ (restrictionVirtual S ρ).support.filter (fun τ => τ.degree = 2),
      ((restrictionVirtual S ρ) τ).toNat) := by
  apply degree_two_multiplicity_odd (restriction S ρ) hdegree hS ⟨z.val, hzS⟩
    (faithful_restriction_sign S ρ hfaithful hcenter z hz hzS) hderived s hs
  simpa [Irr.degree, OrdinaryIrreducibleCharacter.degree] using hsize

end Feit.TwiceOddRestrictionDegreesR2
