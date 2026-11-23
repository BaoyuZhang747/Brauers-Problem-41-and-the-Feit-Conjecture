import Feit.SourceUnequalCentralProductR6
import Feit.SourceUniformScalarValueR6

/-! The literal normalized unequal central exponent of the same-psi source.
The extra B*Q/2 term comes from the derived product -L on the second coset.
Only the actual normalized lambda choice is explicit; no central-character
value or product exponent is a premise. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUnequalCentralExponentR6
open FiniteTorusCharacterFourierR3 SourceScalarCentralWeightR6
open SourceScalarDeterminantBridgeR5 SourceScalarDualOrbitsR5
open SourceFiniteFieldConventionR5 OrdinaryUniformRootCosetR6
open FiniteSourceTwoColourTorusR6 StaircaseYoungDiagramsR2
open SourceUniformEigenvalueProductR6 SourceUniformScalarValueR6
open SourceUnequalCentralProductR6 ScalarRootJoinCongruenceR3

def productExponent (N k a b : ℕ) (ε t : ℤ) : ℤ :=
  (((staircase a).card + (staircase b).card : ℕ) : ℤ) * sourceExponent N k ε t +
    ((staircase b).card : ℤ) * ((N/2 : ℕ) : ℤ)

def centralExponent (N k a b : ℕ) (ε t : ℤ) : ℤ := ε * productExponent N k a b ε t

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : Convention L p)

include F in
theorem psi_neg_one (htwo : Nat.Coprime 2 p) : (ψ (-1:Lˣ)).val=(-1:ℂˣ) := by
  have he := psi_eigenvalueProduct F L p ψ 2 htwo (1:Lˣ)
  rw [eigenvalueProduct_source 2 F p ψ htwo (1:Lˣ), eigenvalueProduct_complex] at he
  simpa using he

variable (φ : MulAut Lˣ) (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p)
  (lam : Lˣ) (a b : ℕ) (ha : 0<a) (hb : 0<b) (hstable : Stable φ k lam)
  [Finite (fixedTorus φ (rank k a b).factorial)]
  (N : ℕ) [NeZero N] (ε t : ℤ) (hN : Even N)
  (hnormalized : (ψ lam).val=chosenRoot k N ε t)

include hN hnormalized in
theorem psi_weightedNorm :
    (ψ (weightedNorm L φ (rank k a b).factorial (rank k a b)
      (labels φ k lam hstable F p ψ h2kp a b ha hb)).val).val =
      primitiveUnit N ^ productExponent N k a b ε t := by
  rw [weightedNorm_source F L p ψ φ k h2kp lam a b ha hb hstable]
  simp only [map_mul,map_pow,Subgroup.coe_mul,Subgroup.coe_pow]
  rw [psi_neg_one F L p ψ (h2kp.coprime_dvd_left (dvd_mul_right 2 k))]
  have hp := psi_eigenvalueProduct F L p ψ k (small_coprime k p h2kp) lam
  rw [hnormalized,normalized_eigenvalueProduct k N ε t (Or.inl hN)] at hp
  rw [hp]
  have hm : (-1:ℂˣ)=primitiveUnit N ^ ((N/2:ℕ):ℤ) := by
    simpa only [halfTerm, Nat.sub_self, Nat.reduceSub, Nat.mul_one, pow_one, zpow_natCast]
      using (primitiveUnit_halfTerm 2 N (Or.inl hN)).symm
  rw [hm,← zpow_add,← zpow_natCast _ (staircase a).card,
    ← zpow_natCast _ (staircase b).card,← zpow_mul,← zpow_mul,← zpow_add]
  congr 1
  simp only [productExponent,Nat.cast_add]
  ring

variable (Q : ℤ) (hφ : ∀x,φ x=x^Q) (hQzero : (Q:L)=0)
  (hQN : Q-1=ε*(N:ℤ))

include hN hnormalized hQN in
theorem normalized_pairing (c : fixedTorus φ 1) :
    dualCharacter F L p ψ φ Q hφ hQzero 1 Nat.one_pos
      (weightedNorm L φ (rank k a b).factorial (rank k a b)
        (labels φ k lam hstable F p ψ h2kp a b ha hb)) c =
      (ψ c.val).val ^ centralExponent N k a b ε t := by
  have hdiv : (N:ℤ) ∣ Q^1-1 := by
    rw [pow_one,hQN]
    exact dvd_mul_left _ _
  have hquot : (Q^1-1)/(N:ℤ)=ε := by
    rw [pow_one,hQN,Int.mul_ediv_cancel _ (by exact_mod_cast (NeZero.ne N) : (N:ℤ)≠0)]
  have hs : SourceScalarTorusConventionR4.character L p (torsionConvention F L p ψ)
      φ Q hφ hQzero 1 Nat.one_pos
      (weightedNorm L φ (rank k a b).factorial (rank k a b)
        (labels φ k lam hstable F p ψ h2kp a b ha hb)) =
      SignedComplexRootsR4.root (N:ℤ)^productExponent N k a b ε t := by
    rw [source_character_eq_psi,
      psi_weightedNorm F L p ψ φ k h2kp lam a b ha hb hstable N ε t hN hnormalized]
    rfl
  have he := SourceRankOneLatticePairingR5.pairing_eq_source_power L p
    (torsionConvention F L p ψ) φ Q hφ hQzero 1 Nat.one_pos N (NeZero.pos N) hdiv
    (productExponent N k a b ε t)
    (weightedNorm L φ (rank k a b).factorial (rank k a b)
      (labels φ k lam hstable F p ψ h2kp a b ha hb)) hs c
  change dualCharacter F L p ψ φ Q hφ hQzero 1 Nat.one_pos _ c =
    (ψ (c.val ^ (((Q^1-1)/(N:ℤ))*productExponent N k a b ε t))).val at he
  simpa only [hquot,map_zpow,Subgroup.coe_zpow,centralExponent] using he

variable [IsAlgClosed L] (hQ : ∀d:ℕ,0<d → Q^d≠1 ∧ Q^d≠ -1)

include hN hnormalized hQN in
theorem normalized_centralWeight (c : fixedTorus φ 1) :
    FiniteDualScalarExpressionsR6.centralWeight L φ Q hφ hQ
      (rank k a b).factorial (Nat.factorial_pos _) (rank k a b) c
      (labelsEquiv F L p ψ φ Q hφ hQzero (rank k a b).factorial
        (Nat.factorial_pos _) (rank k a b)
        (labels φ k lam hstable F p ψ h2kp a b ha hb)) =
      ((ψ c.val).val:ℂ)^centralExponent N k a b ε t := by
  rw [centralWeight_eq_weightedNorm F L p ψ φ Q hφ hQzero hQ,
    normalized_pairing F L p ψ φ k h2kp lam a b ha hb hstable N ε t hN hnormalized
      Q hφ hQzero hQN]
  simp only [Units.val_zpow_eq_zpow_val]

end Feit.SourceUnequalCentralExponentR6
