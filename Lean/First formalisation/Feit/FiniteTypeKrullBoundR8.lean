import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Finite upper bounds, sufficient for finite-type geometry. The PID and
prime-fiber arguments below follow the proved Mathlib PID/Polynomial
arguments (Jingting Wang et al., Apache 2.0), without importing the unrelated
power-series/height closure needed for the exact polynomial dimension.
No `proof_wanted` polynomial dimension declaration is used. -/

noncomputable section
open Order
namespace Feit.FiniteTypeKrullBoundR8

private theorem pid_bound (R : Type*) [CommRing R] [IsPrincipalIdealRing R] :
    Ring.KrullDimLE 1 R := by
  refine Ring.krullDimLE_one_iff.2 fun I hI => or_iff_not_imp_left.2 fun hI' => ?_
  rw [minimalPrimes_eq_minimals, Set.notMem_ofPred_iff,
    not_minimal_iff_exists_lt hI] at hI'
  obtain ⟨P, hlt, hP⟩ := hI'
  have := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have : (I.map (Ideal.Quotient.mk P)).IsMaximal := by
    have := Ideal.map_isPrime_of_surjective (f := Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective (I := I) (by simpa using hlt.le)
    refine Ideal.IsPrime.to_maximal_ideal ?_
    rw [ne_eq, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hlt.not_ge
  have := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective (K := I.map (Ideal.Quotient.mk P))
  simpa [Ideal.comap_map_of_surjective' (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective, hlt.le] using this

theorem polynomial_bound (R : Type*) [CommRing R] :
    ringKrullDim (Polynomial R) ≤ 2 * ringKrullDim R + 1 := by
  rw [ringKrullDim, ringKrullDim]
  apply Order.krullDim_le_of_krullDim_preimage_le' (PrimeSpectrum.comap Polynomial.C)
    ?_ (fun p => ?_)
  · exact fun {a b} h => Ideal.comap_mono h
  · rw [show Polynomial.C = algebraMap R (Polynomial R) from rfl,
      Order.krullDim_eq_of_orderIso (PrimeSpectrum.preimageOrderIsoFiber R (Polynomial R) p),
      ← ringKrullDim, ← ringKrullDim_eq_of_ringEquiv
        (Polynomial.polyEquivTensor R p.asIdeal.ResidueField).toRingEquiv,
      ← Ring.krullDimLE_iff]
    exact pid_bound _

theorem mvPolynomial_bound (k : Type*) [Field k] (ι : Type*) [Finite ι] :
    ∃ n : ℕ, ringKrullDim (MvPolynomial ι k) ≤ (n : WithBot ℕ∞) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, (ringKrullDim_eq_of_ringEquiv
      (MvPolynomial.renameEquiv k e).toRingEquiv).le.trans hn⟩
  | h_empty =>
    refine ⟨0, ?_⟩
    rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.isEmptyRingEquiv k _)]
    exact (Order.krullDim_eq_zero_of_unique (α := PrimeSpectrum k)).le
  | h_option ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨2*n+1, ?_⟩
    rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.optionEquivLeft k _).toRingEquiv]
    calc
      ringKrullDim (Polynomial (MvPolynomial _ k)) ≤
          2 * ringKrullDim (MvPolynomial _ k) + 1 := polynomial_bound _
      _ ≤ (2*n+1 : ℕ) := by exact_mod_cast (add_le_add_right (mul_le_mul_left' hn 2) 1)

theorem finiteType_bound (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] : ∃ n : ℕ, ringKrullDim A ≤ (n : WithBot ℕ∞) := by
  obtain ⟨s, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType k A)
  obtain ⟨n, hn⟩ := mvPolynomial_bound k s
  exact ⟨n, (ringKrullDim_le_of_surjective f.toRingHom hf).trans hn⟩

end Feit.FiniteTypeKrullBoundR8
