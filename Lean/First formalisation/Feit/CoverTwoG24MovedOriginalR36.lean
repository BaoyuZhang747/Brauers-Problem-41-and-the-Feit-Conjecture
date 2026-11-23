import Feit.DoubleCoverOddLiftR36
import Feit.DoubleCoverAutomorphismCasesR36
import Feit.CyclicCentreSourceR12
import Feit.CyclotomicParityNormalization

/-! The original moved-character branch for the printed double cover.
The actual odd-order quotient element is lifted natively. The retained
cyclic-centre construction supplies the literal lower and its properness;
the same quotient action supplies the full character stabilizer. -/
noncomputable section
namespace Feit.CoverTwoG24MovedOriginalR36

variable {N Q : Type*} [Group N] [Group Q]
  [Finite N] [Nontrivial N] [Group.IsPerfect N]

theorem original_moved (p : N →* Q) (hp : Function.Surjective p)
    (hker : p.ker = Subgroup.center N) (hcard : Nat.card p.ker = 2)
    (hindex : (innerAutomorphisms Q).index = 2) (gamma : MulAut N)
    (houter : CenterQuotientAutomorphisms.automorphismHom p hp hker gamma ∉
      innerAutomorphisms Q) (rho : OrdinaryIrreducibleCharacter N)
    (hfaithful : Function.Injective rho.representation)
    (hmoved : ∃ n : N, rho.character (gamma n) ≠ rho.character n)
    (u : Q) (hodd : Odd (orderOf u))
    (htable : rho.field ≤ cyclotomicField (orderOf u))
    (hBrauer : BrauerRealisationInput N) :
    ∃ x : N, p x = u ∧ orderOf x = orderOf u ∧
      ∃ P : CyclotomicMatchedPairRealization N rho rho.automorphismStabilizer,
        P.ambient = N ∧ HEq P.lower (Subgroup.center N ⊔ Subgroup.zpowers x) ∧
        P.pair.lowerDimension = 1 ∧ P.pair.alpha.degree = 1 ∧
        P.pair.alpha.field = cyclotomicField (orderOf u) := by
  obtain ⟨x, hpx, hx⟩ := DoubleCoverOddLiftR36.exists_odd_order_lift p hp hcard u hodd
  have hfaithfulZ : Function.Injective rho.centralCharacter :=
    rho.centralCharacter_injective_iff.mpr (hfaithful.comp Subtype.val_injective)
  have hZ : Nat.card (Subgroup.center N) = 2 := by simpa only [hker] using hcard
  obtain ⟨P, hambient, hlower, hdim, hdegree, hfield⟩ :=
    CyclicCentreSourceR12.exists_realization rho hfaithfulZ
      (Group.IsPerfect.not_isMulCommutative (G := N)) x (orderOf u) hx htable hBrauer
  rw [hZ, hodd.coprime_two_right.lcm_eq_mul, Nat.mul_comm (orderOf u) 2,
    cyclotomicField_two_mul_of_odd hodd] at hfield
  refine ⟨x, hpx, hx, ?_⟩
  rw [DoubleCoverAutomorphismCasesR36.stabilizer_of_moved
    p hp hker hindex gamma houter rho hmoved]
  exact ⟨P, hambient, hlower, hdim, hdegree, hfield⟩

end Feit.CoverTwoG24MovedOriginalR36
