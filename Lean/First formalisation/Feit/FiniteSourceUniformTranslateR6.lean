import Feit.FiniteSourceUniformStabilizerR6

/-! Scalar translates of the literal uniform staircase indicator. Equality
of labels is equivalent to equality of the original k-point cosets. Only
k prime to p is required, so this argument retains characteristic two. -/

noncomputable section
namespace Feit.FiniteSourceUniformTranslateR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open ScalarCosetStabilizerR3 StaircaseYoungDiagramsR2
open FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3 SourceScalarLabelActionR5

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p)
  (lam mu : Lˣ) (hlam : Stable φ k lam) (hmu : Stable φ k mu)
  (a : ℕ) (ha : 0 < a)
  [Finite (fixedTorus φ (rank k a).factorial)]

theorem labels_scalar_eq_iff (c : fixedTorus φ 1) :
    scalarLabelAction F L p ψ φ Q hφ hQ (rank k a).factorial
      (Nat.factorial_pos _) (rank k a) c (labels φ k lam hlam a F p ψ hkp ha) =
        labels φ k mu hmu a F p ψ hkp ha ↔
      coset k (c.val * lam) = coset k mu := by
  classical
  let ell := labels φ k lam hlam a F p ψ hkp ha
  let ell' := labels φ k mu hmu a F p ψ hkp ha
  let e := boundedScalarPermutation F L p ψ φ Q hφ hQ (rank k a).factorial
    (Nat.factorial_pos _) (rank k a) c
  let inc := DivisorTorusPairingR4.inclusion φ 1 (rank k a).factorial (one_dvd _)
  constructor
  · intro heq
    let x : coset k lam := ⟨lam, self_mem_support _ _⟩
    let s := supportPoint φ k lam hlam a F p ψ hkp ha x
    let o := pointOrbit _ (rank k a) s
    have h0 : ell.val o = staircase a :=
      labels_supportPoint φ k lam hlam a F p ψ hkp ha x
    have he := scalarLabelAction_apply F L p ψ φ Q hφ hQ (rank k a).factorial
      (Nat.factorial_pos _) (rank k a) c ell o
    change (scalarLabelAction F L p ψ φ Q hφ hQ (rank k a).factorial
      (Nat.factorial_pos _) (rank k a) c ell).val (e o) = ell.val o at he
    rw [heq, h0] at he
    have hv := labels_apply φ k mu hmu a F p ψ hkp ha (e o) (inc c * s.val) rfl
    change ell'.val (e o) = _ at hv
    rw [hv] at he
    have hm : c.val * lam ∈ coset k mu := by
      by_contra hn
      change (if c.val * lam ∈ coset k mu then _ else _) = _ at he
      rw [if_neg hn] at he
      exact staircase_ne_bot ha he.symm
    exact ((support_eq_iff _ _ _).mpr hm).symm
  · intro hc
    apply Subtype.ext
    funext o
    obtain ⟨o, rfl⟩ := e.surjective o
    rw [scalarLabelAction_apply]
    obtain ⟨x, hx⟩ := Quotient.exists_rep o.val
    have hx' : Quotient.mk _ (inc c * x) = (e o).val := by
      change scalarOrbitAction F L p ψ φ Q hφ hQ (rank k a).factorial
        (Nat.factorial_pos _) c (Quotient.mk _ x) =
          scalarOrbitAction F L p ψ φ Q hφ hQ (rank k a).factorial
            (Nat.factorial_pos _) c o.val
      exact congrArg _ hx
    rw [labels_apply φ k lam hlam a F p ψ hkp ha o x hx,
      labels_apply φ k mu hmu a F p ψ hkp ha (e o) (inc c * x) hx']
    change (if x.val ∈ coset k lam then _ else _) =
      (if c.val * x.val ∈ coset k mu then _ else _)
    rw [← hc]
    have hm : c.val * x.val ∈ coset k (c.val * lam) ↔ x.val ∈ coset k lam := by
      change (c.val * lam)⁻¹ * (c.val * x.val) ∈ rootsOfUnity k L ↔
        lam⁻¹ * x.val ∈ rootsOfUnity k L
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rw [hm]

end Feit.FiniteSourceUniformTranslateR6
