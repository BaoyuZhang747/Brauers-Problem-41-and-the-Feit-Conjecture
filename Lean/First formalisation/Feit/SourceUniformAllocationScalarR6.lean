import Feit.SourceUniformSupportScalarR6

/-! The literal scalar in a one-box-per-orbit allocation. The final
negative-letter expansion contributes (-1)^(degree-1), once per supported
orbit. Its original same-psi scalar value is a nonzero rational sign times
the primitive power fixed by the source normalization. No beta value or
theta-functional equality is assumed. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUniformAllocationScalarR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open SourceScalarDualOrbitsR5 SourceScalarDeterminantBridgeR5
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open SourceUniformSupportScalarR6 SourceUniformCentralWeightR6
open SourceUniformScalarValueR6 FiniteDualSupportAdamsR6
open FiniteNewtonDeterminantR3 StaircaseAdamsProductR6

theorem allocationWeight_singleton {O σ : Type*} [Fintype O] (a : ℕ)
    (i : Fin a) (d : O → ℕ) (P : O → ℕ → MvPolynomial σ ℂ) (c : O → ℂ) :
    allocationWeight d P (fun o => MvPolynomial.C (c o)) (fun _ => {i}) =
      (∏ o, diagramExpression (P o) (StaircaseSubsetDiagramsR6.stripDiagram a {i})) *
      MvPolynomial.C (∏ o, (-1 : ℂ) ^ (d o - 1) * c o) := by
  simp only [allocationWeight, Finset.card_singleton, pow_one, Finset.prod_mul_distrib,
    map_mul, map_prod, map_pow, map_neg, map_one]

section Weight
variable (L : Type*) [Field L] [IsAlgClosed L] (φ : MulAut Lˣ)
  (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m : ℕ) (hm : 0 < m) (n : ℕ) [Finite (fixedTorus φ m)]

def signedSupportWeight (lam : Labels φ m ℂ n) (c : fixedTorus φ 1) : ℂ :=
  ∏ o : Support φ m n lam, (-1 : ℂ) ^ (supportDegree φ m n lam o - 1) *
    FiniteDualScalarExpressionsR6.orbitWeight L φ Q hφ hQ m hm n c o.val

theorem signedSupportWeight_factor (lam : Labels φ m ℂ n) (c : fixedTorus φ 1) :
    signedSupportWeight L φ Q hφ hQ m hm n lam c =
      (-1 : ℂ) ^ (∑ o : Support φ m n lam, (supportDegree φ m n lam o - 1)) *
      ∏ o : Support φ m n lam,
        FiniteDualScalarExpressionsR6.orbitWeight L φ Q hφ hQ m hm n c o.val := by
  rw [signedSupportWeight, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
end Weight

variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (k : ℕ) [NeZero k] (hkp : k.Coprime p)
  (lam : Lˣ) (a : ℕ) (ha : 0 < a) (hstable : Stable φ k lam)
  [Finite (fixedTorus φ (rank k a).factorial)]
  (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQzero : (Q : L) = 0)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)

theorem uniform_support_pairing (c : fixedTorus φ 1) :
    (∏ o : Support φ (rank k a).factorial (rank k a)
      (labelsEquiv F L p ψ φ Q hφ hQzero (rank k a).factorial
        (Nat.factorial_pos _) (rank k a) (labels φ k lam hstable a F p ψ hkp ha)),
      FiniteDualScalarExpressionsR6.orbitWeight L φ Q hφ hQ
        (rank k a).factorial (Nat.factorial_pos _) (rank k a) c o.val) =
      (dualCharacter F L p ψ φ Q hφ hQzero 1 Nat.one_pos
        (supportNorm L φ (rank k a).factorial (rank k a)
          (labels φ k lam hstable a F p ψ hkp ha)) c : ℂ) :=
  supportWeight_eq_supportNorm L φ (rank k a).factorial (rank k a)
    F p ψ Q hφ hQzero hQ (Nat.factorial_pos _)
    (labels φ k lam hstable a F p ψ hkp ha) c

theorem uniform_rat_primitive (N : ℕ) [NeZero N] (ε b : ℤ)
    (hε : ε = 1 ∨ ε = -1) (hQN : Q - 1 = ε * (N : ℤ))
    (hpar : Even N ∨ Odd k)
    (hnormalized : (ψ lam).val = ScalarRootJoinCongruenceR3.chosenRoot k N ε b)
    (h : ℕ) (hh : 0 < h) (c : fixedTorus φ 1) (horder : orderOf c.val = h) :
    ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ s ≠ 0 ∧
      (∏ o : Support φ (rank k a).factorial (rank k a)
        (labelsEquiv F L p ψ φ Q hφ hQzero (rank k a).factorial
          (Nat.factorial_pos _) (rank k a) (labels φ k lam hstable a F p ψ hkp ha)),
        FiniteDualScalarExpressionsR6.orbitWeight L φ Q hφ hQ
          (rank k a).factorial (Nat.factorial_pos _) (rank k a) c o.val) =
        (s : ℂ) * ((ψ c.val).val : ℂ) ^ b ∧
      IsPrimitiveRoot (((ψ c.val).val : ℂ) ^ b) (h / Nat.gcd h b.natAbs) := by
  let : Finite (fixedTorus φ (rank k 1).factorial) :=
    finite_fixedTorus F L p ψ φ Q hφ hQzero (rank k 1).factorial (Nat.factorial_pos _)
  obtain ⟨s, hs, he, hp⟩ := normalized_pairing_rat_primitive F L p ψ k hkp φ lam hstable
    Q hφ hQzero N ε b hε hQN hpar hnormalized h hh c horder
  refine ⟨s, hs, ?_, ?_, hp⟩
  · rcases hs with hs | hs <;> simp [hs]
  · rw [uniform_support_pairing F L p ψ φ k hkp lam a ha hstable Q hφ hQzero hQ c,
      supportNorm_uniform_one F L p ψ φ k hkp lam a ha hstable]
    exact he

theorem uniform_signed_rat_primitive (N : ℕ) [NeZero N] (ε b : ℤ)
    (hε : ε = 1 ∨ ε = -1) (hQN : Q - 1 = ε * (N : ℤ))
    (hpar : Even N ∨ Odd k)
    (hnormalized : (ψ lam).val = ScalarRootJoinCongruenceR3.chosenRoot k N ε b)
    (h : ℕ) (hh : 0 < h) (c : fixedTorus φ 1) (horder : orderOf c.val = h) :
    ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ s ≠ 0 ∧
      signedSupportWeight L φ Q hφ hQ (rank k a).factorial
        (Nat.factorial_pos _) (rank k a)
        (labelsEquiv F L p ψ φ Q hφ hQzero (rank k a).factorial
          (Nat.factorial_pos _) (rank k a) (labels φ k lam hstable a F p ψ hkp ha)) c =
        (s : ℂ) * ((ψ c.val).val : ℂ) ^ b ∧
      IsPrimitiveRoot (((ψ c.val).val : ℂ) ^ b) (h / Nat.gcd h b.natAbs) := by
  let : Finite (fixedTorus φ (rank k 1).factorial) :=
    finite_fixedTorus F L p ψ φ Q hφ hQzero (rank k 1).factorial (Nat.factorial_pos _)
  let ld := labelsEquiv F L p ψ φ Q hφ hQzero (rank k a).factorial
    (Nat.factorial_pos _) (rank k a) (labels φ k lam hstable a F p ψ hkp ha)
  let e := ∑ o : Support φ (rank k a).factorial (rank k a) ld,
    (supportDegree φ (rank k a).factorial (rank k a) ld o - 1)
  obtain ⟨s, hs, he, hp⟩ := normalized_pairing_rat_primitive F L p ψ k hkp φ lam hstable
    Q hφ hQzero N ε b hε hQN hpar hnormalized h hh c horder
  have hw : signedSupportWeight L φ Q hφ hQ (rank k a).factorial
      (Nat.factorial_pos _) (rank k a) ld c =
      (-1 : ℂ) ^ e * ((s : ℂ) * ((ψ c.val).val : ℂ) ^ b) := by
    rw [signedSupportWeight_factor, uniform_support_pairing F L p ψ φ k hkp lam a ha hstable
      Q hφ hQzero hQ c, supportNorm_uniform_one F L p ψ φ k hkp lam a ha hstable, he]
  have ht : ((-1 : ℚ) ^ e * s) = 1 ∨ ((-1 : ℚ) ^ e * s) = -1 := by
    rcases neg_one_pow_eq_or ℚ e with hsign | hsign <;>
      rcases hs with hs | hs <;> simp [hsign, hs]
  refine ⟨(-1 : ℚ) ^ e * s, ht, ?_, ?_, hp⟩
  · rcases ht with ht | ht <;> simp [ht]
  · change signedSupportWeight L φ Q hφ hQ (rank k a).factorial
      (Nat.factorial_pos _) (rank k a) ld c = _
    rw [hw]
    push_cast
    rw [mul_assoc]

end Feit.SourceUniformAllocationScalarR6
