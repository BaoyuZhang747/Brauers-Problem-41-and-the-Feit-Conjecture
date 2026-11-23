import Feit.ExponentialSequenceAlgebraR11
import Feit.FiniteGeneratedPowerImageR11

/-! One refined progression for all quotients whose bases lie in the
same actual finitely generated multiplicative group. -/
noncomputable section
open scoped BigOperators
namespace Feit.ExponentialProgressionR11
open ExponentialSequenceAlgebraR11
variable (K G : Type*) [Field K] [CommGroup G] (rho : G →* Kˣ)

def powerTerm (M : ℕ) : G →* MonoidAlgebra K ((powMonoidHom (α := G) M).range) where
  toFun g := MonoidAlgebra.single ((powMonoidHom (α := G) M).rangeRestrict g) (rho g : K)
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' g h := by simp

def progressionPush (M : ℕ) : MonoidAlgebra K G →ₐ[K]
    MonoidAlgebra K ((powMonoidHom (α := G) M).range) :=
  MonoidAlgebra.lift K _ G (powerTerm K G rho M)

def powerEmbedding (M : ℕ) : (powMonoidHom (α := G) M).range →* Kˣ :=
  rho.comp (powMonoidHom (α := G) M).range.subtype

theorem powerEmbedding_injective (hrho : Function.Injective rho) (M : ℕ) :
    Function.Injective (powerEmbedding K G rho M) :=
  hrho.comp Subtype.val_injective

theorem evaluate_progressionPush (M : ℕ) (a : MonoidAlgebra K G) (n : ℕ) :
    evaluate K _ (powerEmbedding K G rho M) 0 (progressionPush K G rho M a)
        (Multiplicative.ofAdd n) =
      evaluate K G rho 0 a (Multiplicative.ofAdd (1+M*n)) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
  | single g c =>
    simp [evaluate, progressionPush, MonoidAlgebra.lift_single, powerTerm,
      shiftedPowers, powerEmbedding, pow_add, pow_mul, mul_assoc]

def quotient (a d : MonoidAlgebra K G) (b : ℕ) : K :=
  evaluate K G rho 0 a (Multiplicative.ofAdd b) /
    evaluate K G rho 0 d (Multiplicative.ofAdd b)

theorem common_progression [Group.FG G] (hrho : Function.Injective rho)
    {J : Type*} (a d : J → MonoidAlgebra K G) (M0 : ℕ) (hM0 : 0<M0)
    (hd : ∀ j n, evaluate K G rho 0 (d j) (Multiplicative.ofAdd (1+M0*n)) ≠ 0) :
    ∃ M : ℕ, 0<M ∧ M0∣M ∧ ∀ j,
      (Set.Finite (Set.range (fun n : ℕ => quotient K G rho (a j) (d j) (1+M*n))) →
        ∀ n, quotient K G rho (a j) (d j) (1+M*n) = quotient K G rho (a j) (d j) 1) ∧
      ((∃ B : ℕ, ∀ n, B≤n → quotient K G rho (a j) (d j) (1+M*n) = 0) →
        quotient K G rho (a j) (d j) 1 = 0) := by
  classical
  obtain ⟨M, hM, hdiv, huniq⟩ :=
    FiniteGeneratedPowerImageR11.exists_uniqueProds_powerRange G M0 hM0
  letI : UniqueProds ((powMonoidHom (α := G) M).range) := huniq
  refine ⟨M, hM, hdiv, ?_⟩
  obtain ⟨t, ht⟩ := hdiv
  have hindex (n : ℕ) : 1+M*n = 1+M0*(t*n) := by rw [ht, Nat.mul_assoc]
  intro j
  let ap := progressionPush K G rho M (a j)
  let dp := progressionPush K G rho M (d j)
  have hdp (n : ℕ) : evaluate K _ (powerEmbedding K G rho M) 0 dp
      (Multiplicative.ofAdd n) ≠ 0 := by
    rw [show dp = progressionPush K G rho M (d j) from rfl,
      evaluate_progressionPush, hindex]
    exact hd j (t*n)
  have hq (n : ℕ) : evaluate K _ (powerEmbedding K G rho M) 0 ap
      (Multiplicative.ofAdd n) / evaluate K _ (powerEmbedding K G rho M) 0 dp
      (Multiplicative.ofAdd n) = quotient K G rho (a j) (d j) (1+M*n) := by
    simp only [ap, dp, evaluate_progressionPush, quotient]
  constructor
  · intro hfin
    have hE (n : ℕ) : evaluate K _ (powerEmbedding K G rho M) 0 ap
        (Multiplicative.ofAdd n) / evaluate K _ (powerEmbedding K G rho M) 0 dp
        (Multiplicative.ofAdd n) ∈ hfin.toFinset := by
      rw [hq, Set.Finite.mem_toFinset]
      exact ⟨n, rfl⟩
    have hc := finite_range_quotient_constant K _ (powerEmbedding K G rho M)
      (powerEmbedding_injective K G rho hrho M) ap dp hdp hfin.toFinset hE
    intro n
    simpa only [hq, Nat.mul_zero, Nat.add_zero] using hc n
  · rintro ⟨B, hB⟩
    have hz (n : ℕ) : evaluate K _ (powerEmbedding K G rho M) 0 ap
        (Multiplicative.ofAdd (B+n)) / evaluate K _ (powerEmbedding K G rho M) 0 dp
        (Multiplicative.ofAdd (B+n)) = 0 := by
      rw [hq]
      exact hB (B+n) (Nat.le_add_right B n)
    have hc := quotient_zero_at_zero_of_tail K _ (powerEmbedding K G rho M)
      (powerEmbedding_injective K G rho hrho M) ap dp hdp B hz
    simpa only [hq, Nat.mul_zero, Nat.add_zero] using hc

end Feit.ExponentialProgressionR11
