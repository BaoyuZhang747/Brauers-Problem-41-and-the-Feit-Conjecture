import Feit.ExponentialProgressionR11

/-! The finite-exponential lemma for any finite collection of literal
quotients of finite exponential sums. One positive refinement works
simultaneously; all bases are merely nonzero field elements. -/
noncomputable section
open scoped BigOperators
namespace Feit.FiniteExponentialR11
variable (K : Type*) [Field K]

def exponential {I : Type*} [Fintype I] (c alpha : I → K) (b : ℕ) : K :=
  ∑ i, c i * alpha i ^ b

def quotientSequence {I J : Type*} [Fintype I] [Fintype J]
    (c alpha : I → K) (d beta : J → K) (b : ℕ) : K :=
  exponential K c alpha b / exponential K d beta b

theorem finite_collection {S : Type*} [Fintype S]
    {I J : S → Type*} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]
    (c alpha : (s : S) → I s → K) (d beta : (s : S) → J s → K)
    (halpha : ∀ s i, alpha s i ≠ 0) (hbeta : ∀ s j, beta s j ≠ 0)
    (M0 : ℕ) (hM0 : 0<M0)
    (hden : ∀ s n, exponential K (d s) (beta s) (1+M0*n) ≠ 0) :
    ∃ M : ℕ, 0<M ∧ M0∣M ∧ ∀ s,
      (Set.Finite (Set.range (fun n : ℕ =>
          quotientSequence K (c s) (alpha s) (d s) (beta s) (1+M*n))) →
        ∀ n, quotientSequence K (c s) (alpha s) (d s) (beta s) (1+M*n) =
          quotientSequence K (c s) (alpha s) (d s) (beta s) 1) ∧
      ((∃ B : ℕ, ∀ n, B≤n →
          quotientSequence K (c s) (alpha s) (d s) (beta s) (1+M*n) = 0) →
        quotientSequence K (c s) (alpha s) (d s) (beta s) 1 = 0) := by
  classical
  let base : (Sigma I) ⊕ (Sigma J) → Kˣ :=
    Sum.elim (fun x => Units.mk0 (alpha x.1 x.2) (halpha x.1 x.2))
      (fun x => Units.mk0 (beta x.1 x.2) (hbeta x.1 x.2))
  let G : Subgroup Kˣ := Subgroup.closure (Set.range base)
  letI : Group.FG G := inferInstance
  let liftBase : (Sigma I) ⊕ (Sigma J) → G :=
    fun x => ⟨base x, Subgroup.subset_closure ⟨x, rfl⟩⟩
  let num : S → MonoidAlgebra K G :=
    fun s => ∑ i, MonoidAlgebra.single (liftBase (Sum.inl ⟨s,i⟩)) (c s i)
  let den : S → MonoidAlgebra K G :=
    fun s => ∑ j, MonoidAlgebra.single (liftBase (Sum.inr ⟨s,j⟩)) (d s j)
  have hn (s : S) (b : ℕ) : ExponentialSequenceAlgebraR11.evaluate K G G.subtype 0
      (num s) (Multiplicative.ofAdd b) = exponential K (c s) (alpha s) b := by
    simp [num, ExponentialSequenceAlgebraR11.evaluate, MonoidAlgebra.lift_single,
      ExponentialSequenceAlgebraR11.shiftedPowers, liftBase, base, exponential,
      Finset.sum_apply, smul_eq_mul]
  have hd (s : S) (b : ℕ) : ExponentialSequenceAlgebraR11.evaluate K G G.subtype 0
      (den s) (Multiplicative.ofAdd b) = exponential K (d s) (beta s) b := by
    simp [den, ExponentialSequenceAlgebraR11.evaluate, MonoidAlgebra.lift_single,
      ExponentialSequenceAlgebraR11.shiftedPowers, liftBase, base, exponential,
      Finset.sum_apply, smul_eq_mul]
  have hq (s : S) (b : ℕ) : ExponentialProgressionR11.quotient K G G.subtype
      (num s) (den s) b = quotientSequence K (c s) (alpha s) (d s) (beta s) b := by
    simp only [ExponentialProgressionR11.quotient, hn, hd, quotientSequence]
  have hden' (s : S) (n : ℕ) : ExponentialSequenceAlgebraR11.evaluate K G G.subtype 0
      (den s) (Multiplicative.ofAdd (1+M0*n)) ≠ 0 := by
    rw [hd]
    exact hden s n
  obtain ⟨M, hM, hdiv, hall⟩ := ExponentialProgressionR11.common_progression
    K G G.subtype Subtype.val_injective num den M0 hM0 hden'
  refine ⟨M, hM, hdiv, ?_⟩
  simpa only [hq] using hall

end Feit.FiniteExponentialR11
