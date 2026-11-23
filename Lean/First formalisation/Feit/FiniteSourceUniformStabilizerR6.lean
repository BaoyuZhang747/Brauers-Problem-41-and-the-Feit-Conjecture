import Feit.OrdinaryUniformTorusLabelR6
import Feit.FiniteSourceRootIntersectionR6

/-! Evaluation of the stabilizer of the actual uniform coset label.
The indicator is ordinary's constructed label, with its proved rank and
finite-level support. Its stabilizer is derived by evaluating at the
original scalar lambda, without normalizing lambda by a determinant twist. -/

noncomputable section
namespace Feit.FiniteSourceUniformStabilizerR6
open FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open SourceScalarLabelActionR5 ScalarCosetStabilizerR3

theorem scalar_mul_mem_support_iff {G : Type*} [CommGroup G]
    (H : Subgroup G) (lam c x : G) (hc : c ∈ H) :
    c * x ∈ support H lam ↔ x ∈ support H lam := by
  change lam⁻¹ * (c * x) ∈ H ↔ lam⁻¹ * x ∈ H
  rw [show lam⁻¹ * (c * x) = c * (lam⁻¹ * x) by ac_rfl]
  constructor
  · intro hx
    simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem hc) hx
  · exact H.mul_mem hc

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (hstable : Stable φ k lam) (a : ℕ) (ha : 0 < a)
  [Finite (fixedTorus φ (rank k a).factorial)]

theorem uniform_scalar_fixed_iff (c : fixedTorus φ 1) :
    scalarLabelAction F L p ψ φ Q hφ hQ (rank k a).factorial
      (Nat.factorial_pos _) (rank k a) c
      (labels φ k lam hstable a F p ψ hkp ha) =
        labels φ k lam hstable a F p ψ hkp ha ↔ c.val ^ k = 1 := by
  classical
  let ell := labels φ k lam hstable a F p ψ hkp ha
  let e := boundedScalarPermutation F L p ψ φ Q hφ hQ (rank k a).factorial
    (Nat.factorial_pos _) (rank k a) c
  let inc := DivisorTorusPairingR4.inclusion φ 1 (rank k a).factorial (one_dvd _)
  constructor
  · intro hfix
    let x : coset k lam := ⟨lam, self_mem_support _ _⟩
    let s := supportPoint φ k lam hstable a F p ψ hkp ha x
    let o := pointOrbit _ (rank k a) s
    have h0 : ell.val o = StaircaseYoungDiagramsR2.staircase a :=
      labels_supportPoint φ k lam hstable a F p ψ hkp ha x
    have he := scalarLabelAction_apply F L p ψ φ Q hφ hQ (rank k a).factorial
      (Nat.factorial_pos _) (rank k a) c ell o
    change (scalarLabelAction F L p ψ φ Q hφ hQ (rank k a).factorial
      (Nat.factorial_pos _) (rank k a) c ell).val (e o) = ell.val o at he
    rw [hfix, h0] at he
    have hv := labels_apply φ k lam hstable a F p ψ hkp ha (e o) (inc c * s.val) rfl
    change ell.val (e o) = _ at hv
    rw [hv] at he
    have hm : c.val * lam ∈ coset k lam := by
      by_contra hn
      change (if c.val * lam ∈ coset k lam then _ else _) = _ at he
      rw [if_neg hn] at he
      exact staircase_ne_bot ha he.symm
    change lam⁻¹ * (c.val * lam) ∈ rootsOfUnity k L at hm
    change c.val ∈ rootsOfUnity k L
    simpa only [mul_left_comm, inv_mul_cancel, mul_one] using hm
  · intro hc
    have hcroot : c.val ∈ rootsOfUnity k L := hc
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
    rw [labels_apply φ k lam hstable a F p ψ hkp ha o x hx,
      labels_apply φ k lam hstable a F p ψ hkp ha (e o) (inc c * x) hx']
    change (if x.val ∈ coset k lam then _ else _) =
      (if c.val * x.val ∈ coset k lam then _ else _)
    rw [scalar_mul_mem_support_iff (rootsOfUnity k L) lam c.val x.val hcroot]

def uniformStabilizersEquiv :
    {c : fixedTorus φ 1 //
      scalarLabelAction F L p ψ φ Q hφ hQ (rank k a).factorial
        (Nat.factorial_pos _) (rank k a) c
        (labels φ k lam hstable a F p ψ hkp ha) =
          labels φ k lam hstable a F p ψ hkp ha} ≃
      {c : fixedTorus φ 1 // c.val ^ k = 1} :=
  (Equiv.refl _).subtypeEquiv
    (fun c => uniform_scalar_fixed_iff F L p ψ φ Q hφ hQ k hkp lam hstable a ha c)

theorem uniform_stabilizers_card :
    Nat.card {c : fixedTorus φ 1 //
      scalarLabelAction F L p ψ φ Q hφ hQ (rank k a).factorial
        (Nat.factorial_pos _) (rank k a) c
        (labels φ k lam hstable a F p ψ hkp ha) =
          labels φ k lam hstable a F p ψ hkp ha} = Nat.gcd k (Q - 1).natAbs := by
  rw [Nat.card_congr (uniformStabilizersEquiv F L p ψ φ Q hφ hQ k hkp lam hstable a ha)]
  simpa only [pow_one] using FiniteSourceRootIntersectionR6.rootIntersection_card
    L φ Q hφ F p ψ hQ 1 Nat.one_pos k

end Feit.FiniteSourceUniformStabilizerR6
