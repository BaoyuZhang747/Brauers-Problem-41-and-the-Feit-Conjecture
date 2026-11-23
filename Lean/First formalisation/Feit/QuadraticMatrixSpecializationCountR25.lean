import Feit.QuadraticMatrixDeterminantR13
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring.Basic

/-! The determinant and trace of a quadratic matrix use one count, chosen
before every specialization of the same coefficient matrix. At parameter one,
the specialized trace determines that count. No eigenbasis, multiplicity or
deformation-label formula is supplied. An actual original deformation family
and its specialization to the manuscript's same character remain separate. -/
noncomputable section
namespace Feit.QuadraticMatrixSpecializationCountR25

theorem sum_prod_of_two_values {K : Type*} [CommRing K] (q : K)
    (s : Multiset K) (hs : ∀ x ∈ s, x = q ∨ x = -1) :
    ∃ a ≤ s.card,
      s.prod = (-1 : K) ^ (s.card - a) * q ^ a ∧
      s.sum = (q + 1) * (a : K) - (s.card : K) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | cons x s ih =>
    obtain ⟨a, ha, hp, ht⟩ := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
    rcases hs x (Multiset.mem_cons_self x s) with rfl | rfl
    · refine ⟨a + 1, ?_, ?_, ?_⟩
      · simpa only [Multiset.card_cons] using Nat.succ_le_succ ha
      · rw [Multiset.prod_cons, hp, Multiset.card_cons, Nat.add_sub_add_right, pow_succ]
        ac_rfl
      · rw [Multiset.sum_cons, ht, Multiset.card_cons]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
    · refine ⟨a, ha.trans (by simp), ?_, ?_⟩
      · rw [Multiset.prod_cons, hp, Multiset.card_cons, Nat.add_one, Nat.succ_sub ha,
          pow_succ]
        ac_rfl
      · rw [Multiset.sum_cons, ht, Multiset.card_cons]
        simp only [Nat.cast_add, Nat.cast_one]
        ring

theorem det_trace_count {K I : Type*} [Field K] [IsAlgClosed K]
    [Fintype I] [DecidableEq I] (M : Matrix I I K) (q : K)
    (hM : (M - q • 1) * (M + 1) = 0) :
    ∃ a ≤ Fintype.card I,
      M.det = (-1 : K) ^ (Fintype.card I - a) * q ^ a ∧
      M.trace = (q + 1) * (a : K) - (Fintype.card I : K) := by
  obtain ⟨a, ha, hp, ht⟩ := sum_prod_of_two_values q M.charpoly.roots
    (fun z hz => QuadraticMatrixDeterminantR13.root_eq_or_eq_neg_one M q hM hz)
  have hc : M.charpoly.roots.card = Fintype.card I := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]
  refine ⟨a, hc ▸ ha, ?_, ?_⟩
  · rw [Matrix.det_eq_prod_roots_charpoly, hp, hc]
  · rw [Matrix.trace_eq_sum_roots_charpoly, ht, hc]

theorem domain_det_trace_count {R I : Type*} [CommRing R] [IsDomain R]
    [Fintype I] [DecidableEq I] (M : Matrix I I R) (q : R)
    (hM : (M - q • 1) * (M + 1) = 0) :
    ∃ a ≤ Fintype.card I,
      M.det = (-1 : R) ^ (Fintype.card I - a) * q ^ a ∧
      M.trace = (q + 1) * (a : R) - (Fintype.card I : R) := by
  let K := AlgebraicClosure (FractionRing R)
  let ι : R →+* K :=
    (algebraMap (FractionRing R) K).comp (algebraMap R (FractionRing R))
  have hi : Function.Injective ι :=
    (algebraMap (FractionRing R) K).injective.comp
      (IsFractionRing.injective R (FractionRing R))
  let F : Matrix I I R →+* Matrix I I K := ι.mapMatrix
  have hs : F (q • 1) = ι q • (1 : Matrix I I K) := by
    change (q • (1 : Matrix I I R)).map ι = ι q • 1
    ext i j
    by_cases hij : i = j <;>
      simp [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hij]
  have hK : (F M - ι q • 1) * (F M + 1) = 0 := by
    simpa only [map_mul, map_sub, map_add, map_one, map_zero, hs] using congrArg F hM
  obtain ⟨a, ha, hd, ht⟩ := det_trace_count (F M) (ι q) hK
  refine ⟨a, ha, ?_, ?_⟩
  · apply hi
    simpa only [map_mul, map_pow, map_neg, map_one] using (ι.map_det M).trans hd
  · apply hi
    simpa only [map_sub, map_mul, map_add, map_one, map_natCast] using
      (AddMonoidHom.map_trace ι M).trans ht

theorem specialization_count {R S I : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [Fintype I] [DecidableEq I] (M : Matrix I I R) (q : R)
    (hM : (M - q • 1) * (M + 1) = 0) :
    ∃ a ≤ Fintype.card I,
      M.det = (-1 : R) ^ (Fintype.card I - a) * q ^ a ∧
      ∀ ε : R →+* S, ε q = 1 →
        (2 : S) * (a : S) = (Fintype.card I : S) + (M.map ε).trace := by
  obtain ⟨a, ha, hd, ht⟩ := domain_det_trace_count M q hM
  refine ⟨a, ha, hd, ?_⟩
  intro ε hq
  have he : (M.map ε).trace = (2 : S) * (a : S) - (Fintype.card I : S) := by
    have he' := congrArg ε ht
    simpa only [AddMonoidHom.map_trace, map_sub, map_mul, map_add, map_one,
      map_natCast, hq, one_add_one_eq_two] using he'
  rw [he]
  ring

end Feit.QuadraticMatrixSpecializationCountR25
