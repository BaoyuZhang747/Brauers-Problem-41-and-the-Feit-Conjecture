import Feit.ActualSourceScalarLabelsR5
import Feit.ScalarCosetStabilizerR3

/-! The literal k-torsion subgroup inside an actual scalar fixed torus.
Its cardinal is evaluated through the same whole-unit source convention.
No scalar-label stabilizer cardinal is supplied as an assumption. -/

noncomputable section
namespace Feit.FiniteSourceRootIntersectionR6
open FiniteTorusCharacterFourierR3 ScalarTorusCardinalityR3
open SourceFiniteFieldConventionR5 ActualSourceScalarLabelsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3

variable (L : Type*) [Field L] (φ : MulAut Lˣ) (Q : ℤ)
  (hφ : ∀ x, φ x = x ^ Q)

/-- This equivalence keeps the actual scalar unchanged. -/
def rootIntersectionEquiv (d k : ℕ) :
    {c : fixedTorus φ d // c.val ^ k = 1} ≃
      rootsOfUnity (Nat.gcd k (Q ^ d - 1).natAbs) L where
  toFun c := ⟨c.val.val, by
    rw [← rootsOfUnity_inf_rootsOfUnity]
    refine ⟨c.property, ?_⟩
    rw [← fixedTorus_eq_rootsOfUnity L φ Q hφ d]
    exact c.val.property⟩
  invFun z := by
    have hz : z.val ∈ rootsOfUnity k L ⊓ rootsOfUnity (Q ^ d - 1).natAbs L := by
      rw [rootsOfUnity_inf_rootsOfUnity]
      exact z.property
    exact ⟨⟨z.val, by
      rw [fixedTorus_eq_rootsOfUnity L φ Q hφ d]
      exact hz.2⟩, hz.1⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

@[simp] theorem rootIntersectionEquiv_val (d k : ℕ)
    (c : {c : fixedTorus φ d // c.val ^ k = 1}) :
    (rootIntersectionEquiv L φ Q hφ d k c).val = c.val.val := rfl

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p] (ψ : Convention L p)
  (hQ : (Q : L) = 0)

include F p ψ hφ hQ

theorem rootIntersection_card (d : ℕ) (hd : 0 < d) (k : ℕ) :
    Nat.card {c : fixedTorus φ d // c.val ^ k = 1} =
      Nat.gcd k (Q ^ d - 1).natAbs := by
  let N := (Q ^ d - 1).natAbs
  let g := Nat.gcd k N
  have hN : 0 < N := SourceScalarTorusConventionR4.order_pos L Q hQ d hd
  have hg : 0 < g := by
    dsimp [g]
    rw [Nat.gcd_comm]
    exact Nat.gcd_pos_of_pos_left k hN
  have hgp : g.Coprime p :=
    (SourceScalarTorusConventionR4.order_coprime L p Q hQ d hd).coprime_dvd_left
      (Nat.gcd_dvd_right k N)
  let : NeZero g := ⟨hg.ne'⟩
  rw [Nat.card_congr (rootIntersectionEquiv L φ Q hφ d k)]
  rw [Nat.card_congr (SourceFiniteFieldConventionR5.rootsEquiv F L p ψ g hg hgp).toEquiv]
  exact Complex.card_rootsOfUnity g

omit φ Q hφ hQ in
theorem linear_rootIntersection_card (k : ℕ) :
    Nat.card {c : fixedTorus (scalarFrobenius F L) 1 // c.val ^ k = 1} =
      Nat.gcd k (Nat.card F - 1) := by
  have hq : 1 ≤ Nat.card F := Nat.card_pos
  have habs : ((Nat.card F : ℤ) - 1).natAbs = Nat.card F - 1 := by
    rw [show (Nat.card F : ℤ) - 1 = ((Nat.card F - 1 : ℕ) : ℤ) by omega]
    exact Int.natAbs_natCast _
  simpa only [pow_one, habs] using
    rootIntersection_card L (scalarFrobenius F L) (Nat.card F : ℤ)
      (linear_power F L) F p ψ (linear_cast_zero F L) 1 Nat.one_pos k

omit φ Q hφ hQ in
theorem unitary_rootIntersection_card (k : ℕ) :
    Nat.card {c : fixedTorus (inverseFrobenius F L) 1 // c.val ^ k = 1} =
      Nat.gcd k (Nat.card F + 1) := by
  have habs : (-(Nat.card F : ℤ) - 1).natAbs = Nat.card F + 1 := by
    rw [show -(Nat.card F : ℤ) - 1 = -((Nat.card F + 1 : ℕ) : ℤ) by push_cast; ring]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
  simpa only [pow_one, habs] using
    rootIntersection_card L (inverseFrobenius F L) (-(Nat.card F : ℤ))
      (unitary_power F L) F p ψ (unitary_cast_zero F L) 1 Nat.one_pos k

end Feit.FiniteSourceRootIntersectionR6
