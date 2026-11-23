import Feit.GeometricSourceProfileCycleIterationR8
import Feit.GeometricSourceScalarFactorsR7
import Feit.SourcePermutationCyclePairingR7

/-! The actual source-profile character equals its intrinsic cycle-lattice
monomial with the SAME psi. The original cycle degrees and source factors
are retained. No minimal-cycle relabelling or DL-column comparison is used. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.GeometricSourceProfileLatticePairingR8
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open GeometricSourceTorusTermsR6 GeometricSourceProfileCycleCoordinatesR7
open SourcePermutationCyclePairingR7 SourceTorusExponentCoordinatesR7
open GeometricSourceProfileCycleIterationR8 SourceScalarDeterminantBridgeR5

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (m n : ℕ) [Finite (fixedTorus φ m)] (mu : Labels φ m ℂ n)

theorem profile_pairings (h : ℕ) (hh : 0 < h) (hp : h.Coprime p)
    (y x : Torus φ m n mu) (s : Fin n → rootsOfUnity h L)
    (hroots : ∀ i, (s i).val = dualTuple φ m n mu y i) :
    (∏ c : Cycle φ m n mu, dualCharacter F L p ψ φ Q hφ hQ
      (cycleDegree φ m n mu c) (cycleDegree_pos φ m n mu c) (y c) (x c)) =
    (ψ (∏ i, primalTuple φ m n mu x i ^
      latticeCoefficient F L p ψ h hh hp (Fin n) (permutation φ m n mu) Q s i)).val := by
  have hs : ∀ i, (s (permutation φ m n mu i)).val ^ Q = (s i).val := by
    intro i
    rw [hroots, hroots, ← hφ]
    exact dualTuple_fixed φ m n mu y i
  have ht : ∀ i, primalTuple φ m n mu x (permutation φ m n mu i) =
      primalTuple φ m n mu x i ^ Q := by
    intro i
    rw [primalTuple_fixed, hφ]
  have hc : ∀ c : Cycle φ m n mu,
      dualCharacter F L p ψ φ Q hφ hQ
        (cycleDegree φ m n mu c) (cycleDegree_pos φ m n mu c) (y c) (x c) =
      (ψ (∏ j ∈ Finset.range (cycleDegree φ m n mu c),
        primalTuple φ m n mu x ((permutation φ m n mu)^[j]
          (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu
            ⟨c, ⟨0, cycleDegree_pos φ m n mu c⟩⟩)) ^
        latticeCoefficient F L p ψ h hh hp (Fin n) (permutation φ m n mu) Q s
          ((permutation φ m n mu)^[j]
            (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu
              ⟨c, ⟨0, cycleDegree_pos φ m n mu c⟩⟩)))).val := by
    intro c
    let i := GeometricSourceCycleMatrixR6.indexEquiv φ m n mu
      ⟨c, ⟨0, cycleDegree_pos φ m n mu c⟩⟩
    have hperiod : (permutation φ m n mu)^[cycleDegree φ m n mu c] i = i :=
      permutation_period φ m n mu c
    have hd : dualPoint (Fin n) (permutation φ m n mu) Q L φ hφ
        (fun j => (s j).val) hs (cycleDegree φ m n mu c) i hperiod = y c := by
      apply Subtype.ext
      change (s i).val = (y c).val
      rw [hroots]
      exact (dualTuple_index φ m n mu y c ⟨0, cycleDegree_pos φ m n mu c⟩)
    have ht' : primalPoint (Fin n) (permutation φ m n mu) Q L φ hφ
        (primalTuple φ m n mu x) ht (cycleDegree φ m n mu c) i hperiod = x c := by
      apply Subtype.ext
      exact (primalTuple_index φ m n mu x c ⟨0, cycleDegree_pos φ m n mu c⟩)
    have he := pairing_cycle (Fin n) (permutation φ m n mu) Q F L p ψ φ hφ hQ
      h hh hp s hs (primalTuple φ m n mu x) ht
      (cycleDegree φ m n mu c) (cycleDegree_pos φ m n mu c) i hperiod
    rw [hd, ht'] at he
    exact he
  simp_rw [hc]
  let χ : Lˣ →* ℂˣ :=
    (PrimeToRootConventionR4.primeToRoots p ℂˣ).subtype.comp ψ.toMonoidHom
  change (∏ c : Cycle φ m n mu, χ (∏ j ∈ Finset.range (cycleDegree φ m n mu c),
    primalTuple φ m n mu x ((permutation φ m n mu)^[j]
      (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu
        ⟨c, ⟨0, cycleDegree_pos φ m n mu c⟩⟩)) ^
      latticeCoefficient F L p ψ h hh hp (Fin n) (permutation φ m n mu) Q s
        ((permutation φ m n mu)^[j]
          (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu
            ⟨c, ⟨0, cycleDegree_pos φ m n mu c⟩⟩)))) =
    χ (∏ i, primalTuple φ m n mu x i ^
      latticeCoefficient F L p ψ h hh hp (Fin n) (permutation φ m n mu) Q s i)
  rw [← map_prod]
  exact congrArg χ (prod_profile_cycles φ m n mu
    (fun i => primalTuple φ m n mu x i ^
      latticeCoefficient F L p ψ h hh hp (Fin n) (permutation φ m n mu) Q s i))

theorem torusCharacter_lattice
    (hpower : ∀ r : ℕ, 0 < r → Q ^ r ≠ 1 ∧ Q ^ r ≠ -1)
    (hm : 0 < m) (h : ℕ) (hh : 0 < h) (hp : h.Coprime p)
    (x : Torus φ m n mu) (s : Fin n → rootsOfUnity h L)
    (hroots : ∀ i, (s i).val = dualTuple φ m n mu
      (GeometricSourceScalarFactorsR7.factorScalar F L p ψ φ Q hφ hQ hpower m hm n mu) i) :
    torusCharacter L φ Q hφ hpower m hm n mu x =
      (ψ (∏ i, primalTuple φ m n mu x i ^
        latticeCoefficient F L p ψ h hh hp (Fin n) (permutation φ m n mu) Q s i)).val := by
  rw [GeometricSourceScalarFactorsR7.torusCharacter_pairings F L p ψ φ Q hφ hQ]
  exact profile_pairings F L p ψ φ Q hφ hQ m n mu h hh hp _ x s hroots

end Feit.GeometricSourceProfileLatticePairingR8
