import Feit.G2PlusPhiSixPrimeR29
import Feit.G2PlusSharedOrderPartR30
import Feit.G2PlusEvenFixedSubgroupR30

/-! The original even G2[1] arithmetic and shared-Sylow join. The full Ree
and split G2 order formulas are precise independent background inputs;
the same prime, quotient orders and literal centralizer cover are derived. -/
noncomputable section
set_option Elab.async false
namespace Feit.G2PlusEvenOriginalCoverR30
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient CharacterExtensions
open G2PlusEvenFixedSubgroupR30

variable {X : Type*} [Group X] (sigma : X →* X) (f a b : ℕ)
  (hf : 0 < f) [Finite (fixed sigma (2 * f))]

local notation "phi" => automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)

/-- The literal 2-primary intermediate quotient and remaining odd quotient. -/
theorem quotient_cardinalities (hb : 0 < b) (hfactor : f = 2 ^ a * b)
    (horder : orderOf phi = 2 * f) :
    Nat.card (preimage phi b ⧸ normalInPreimage phi b) = 2 ^ (a + 1) ∧
      Nat.card (Ambient phi ⧸ preimage phi b) = b := by
  have hprod : 2 * f = 2 ^ (a + 1) * b := by
    rw [hfactor, pow_succ]
    ring
  have hg : orderOf (generator phi) = 2 * f := (generator_order phi).trans horder
  have hE : Nat.card (outerSubgroup phi b) = 2 ^ (a + 1) := by
    rw [Nat.card_zpowers, orderOf_pow_of_dvd hb.ne'
      (by rw [hg, hprod]; exact dvd_mul_left b _), hg, hprod]
    exact Nat.mul_div_cancel _ hb
  have hfirst : Nat.card (preimage phi b ⧸ normalInPreimage phi b) = 2 ^ (a + 1) :=
    (Nat.card_congr (preimageQuotientEquiv (normal phi) (outerSubgroup phi b)).toEquiv).trans hE
  have hindex : (preimage phi b).index = (outerSubgroup phi b).index :=
    (outerSubgroup phi b).index_comap_of_surjective (QuotientGroup.mk'_surjective (normal phi))
  have hmul := (outerSubgroup phi b).card_mul_index
  rw [hE, quotient_card, horder] at hmul
  have hsecond : (outerSubgroup phi b).index = b :=
    Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) (a + 1)) (hmul.trans hprod)
  exact ⟨hfirst, hindex.trans hsecond⟩

/-- The selected prime is coprime to the actual intermediate index. -/
theorem prime_not_dvd_index (hb : 0 < b) (hfactor : f = 2 ^ a * b)
    (horder : orderOf phi = 2 * f) (ell : ℕ) (hell : ell.Prime) (hbound : 7 ≤ ell) :
    ¬ ell ∣ (normalInPreimage phi b).index := by
  have hc := (quotient_cardinalities sigma f a b hf hb hfactor horder).1
  rw [Subgroup.index_eq_card, hc]
  intro hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) (hell.dvd_of_dvd_pow hd)
  omega

/-- The SAME original prime and the actual shared Sylow subgroup give the
centralizer cover required by Dudas--Malle. No shared-Sylow input remains. -/
theorem exists_same_prime_cover (ha : 0 < a) (hodd : Odd b)
    (hfactor : f = 2 ^ a * b)
    (hRee : Nat.card (fixed sigma b) = (3 ^ b) ^ 3 * (3 ^ b - 1) * ((3 ^ b) ^ 3 + 1))
    (hG : Nat.card (fixed sigma (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1)) :
    ∃ ell : ℕ, ell.Prime ∧ 7 ≤ ell ∧ orderOf ((3 ^ f : ℕ) : ZMod ell) = 3 ∧
      ell ∣ (3 ^ f) ^ 2 + 3 ^ f + 1 ∧
      ∃ D : Sylow ell (normalInPreimage phi b),
        ∀ x : preimage phi b, ∃ n : normalInPreimage phi b, ∃ c : preimage phi b,
          c ∈ Subgroup.centralizer
            ((D : Subgroup (normalInPreimage phi b)).map (normalInPreimage phi b).subtype :
              Set (preimage phi b)) ∧ x = (n : preimage phi b) * c := by
  have hb : 0 < b := by
    by_contra! hn
    have hz : b = 0 := Nat.eq_zero_of_le_zero hn
    rw [hz, mul_zero] at hfactor
    omega
  have ht : 1 < (3 : ℕ) ^ b := one_lt_pow' (by decide : 1 < (3 : ℕ)) hb.ne'
  have hot : Odd ((3 : ℕ) ^ b) := (by decide : Odd (3 : ℕ)).pow
  have hthree : 3 ∣ (3 : ℕ) ^ b := dvd_pow_self 3 hb.ne'
  have hq : (3 : ℕ) ^ f = (3 ^ b) ^ (2 ^ a) := by
    rw [hfactor, Nat.mul_comm, pow_mul]
  obtain ⟨ell, hell, hbound, _, hnot, ho6, ho3, hdiv⟩ :=
    G2PlusPhiSixPrimeR29.exists_same_prime (3 ^ b) a ht hot hthree ha
  letI : Fact ell.Prime := ⟨hell⟩
  have hpart : (Nat.card (fixed sigma b)).factorization ell =
      (Nat.card (fixed sigma (2 * f))).factorization ell := by
    rw [hRee, hG, hq]
    exact G2PlusSharedOrderPartR30.order_part_eq (3 ^ b) a ell ht hell hbound hnot ho6 ho3
  obtain ⟨D, hcover⟩ := exists_shared_normal_sylow_cover sigma f b
    (Nat.mul_pos (by decide) hf) (even_divisibility hfactor) ell hpart
  refine ⟨ell, hell, hbound, ?_, ?_, D, hcover⟩
  · simpa only [hq] using ho3
  · simpa only [hq] using hdiv

#check quotient_cardinalities
#check prime_not_dvd_index
#check exists_same_prime_cover

end Feit.G2PlusEvenOriginalCoverR30
