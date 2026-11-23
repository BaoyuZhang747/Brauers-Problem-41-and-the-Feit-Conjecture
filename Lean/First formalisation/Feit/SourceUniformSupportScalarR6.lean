import Feit.SourceUniformScalarValueR6
import Feit.FiniteDualSupportAdamsR6

/-! The single-copy support weight of the actual uniform label. Each genuine
minimal orbit occurs once, regardless of the staircase cardinality. The same
source psi and original coset are retained. This is a scalar pairing identity,
not an assertion about beta or a character functional. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUniformSupportScalarR6
open Function BoundedPermutationOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteTorusDualOrbitsR3 SourceScalarCentralWeightR6 SourceScalarDualOrbitsR5
open SourceScalarDeterminantBridgeR5 OrdinaryUniformRootCosetR6
open OrdinaryUniformTorusLabelR6 SourceUniformCentralWeightR6 StaircaseYoungDiagramsR2

section Support
variable (L : Type*) [Field L] (φ : MulAut Lˣ) (m n : ℕ)
  [Finite (fixedTorus φ m)]
local instance : Finite (BoundedOrbits (torusAutomorphism φ m).toEquiv n) :=
  Finite.of_injective Subtype.val Subtype.val_injective
local instance : Fintype (BoundedOrbits (torusAutomorphism φ m).toEquiv n) :=
  Fintype.ofFinite _

def supportNorm (lam : ScalarLabels L φ m n) : fixedTorus φ 1 :=
  ∏ o, scalarNorm φ m o.val ^ (if lam.val o = ⊥ then 0 else 1)

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p) [IsAlgClosed L]
  (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQzero : (Q : L) = 0)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1) (hm : 0 < m)

theorem supportWeight_eq_supportNorm (lam : ScalarLabels L φ m n)
    (c : fixedTorus φ 1) :
    (∏ o : FiniteDualSupportAdamsR6.Support φ m n
      (labelsEquiv F L p ψ φ Q hφ hQzero m hm n lam),
      FiniteDualScalarExpressionsR6.orbitWeight L φ Q hφ hQ m hm n c o.val) =
    (dualCharacter F L p ψ φ Q hφ hQzero 1 Nat.one_pos
      (supportNorm L φ m n lam) c : ℂ) := by
  let ld := labelsEquiv F L p ψ φ Q hφ hQzero m hm n lam
  calc
    _ = ∏ o : FiniteTorusDualLabelsR3.BoundedDualOrbits φ m ℂ n,
        FiniteDualScalarExpressionsR6.orbitWeight L φ Q hφ hQ m hm n c o ^
          (if ld.val o = ⊥ then 0 else 1) := by
      apply Fintype.prod_of_injective
        (fun o : FiniteDualSupportAdamsR6.Support φ m n ld => o.val) Subtype.val_injective
      · intro o ho
        have hz : ld.val o = ⊥ := by
          by_contra hn
          exact ho ⟨⟨o, hn⟩, rfl⟩
        simp [hz]
      · intro o
        simp only [if_neg o.property, pow_one]
    _ = _ := by
      rw [← Equiv.prod_comp (boundedOrbitEquiv F L p ψ φ Q hφ hQzero m hm n)]
      simp only [ld, labelsEquiv_apply, orbitWeight_eq_scalarNorm]
      rw [dualCharacter_symmetric F L p ψ φ Q hφ hQzero 1 Nat.one_pos]
      simp only [supportNorm, map_prod, map_pow, Units.coe_prod, Units.val_pow_eq_pow_val]
      apply Finset.prod_congr rfl
      intro o _
      rw [dualCharacter_symmetric F L p ψ φ Q hφ hQzero 1 Nat.one_pos]
end Support

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (k : ℕ) [NeZero k] (hkp : k.Coprime p)
  (lam : Lˣ) (a : ℕ) (ha : 0 < a) (hstable : Stable φ k lam)
  [Finite (fixedTorus φ (rank k a).factorial)]
local instance : Fintype (fixedTorus φ (rank k a).factorial) := Fintype.ofFinite _
local instance : Fintype (coset k lam) := Fintype.ofFinite _
local instance : Fintype (Orbits (torusAutomorphism φ (rank k a).factorial).toEquiv) :=
  Fintype.ofFinite _
local instance : Finite (BoundedOrbits (torusAutomorphism φ (rank k a).factorial).toEquiv (rank k a)) :=
  Finite.of_injective Subtype.val Subtype.val_injective
local instance : Fintype (BoundedOrbits (torusAutomorphism φ (rank k a).factorial).toEquiv (rank k a)) :=
  Fintype.ofFinite _

theorem supportNorm_uniform_val :
    (supportNorm L φ (rank k a).factorial (rank k a)
      (labels φ k lam hstable a F p ψ hkp ha)).val =
      SourceUniformEigenvalueProductR6.eigenvalueProduct k lam := by
  let d := (rank k a).factorial
  let emb : BoundedOrbits (torusAutomorphism φ d).toEquiv (rank k a) ↪
      Orbits (torusAutomorphism φ d).toEquiv := ⟨Subtype.val, Subtype.val_injective⟩
  change (fixedTorus φ 1).subtype
    (∏ o : BoundedOrbits (torusAutomorphism φ d).toEquiv (rank k a),
      scalarNorm φ d o.val ^ (if orbitLabel φ k lam hstable a d o.val = ⊥ then 0 else 1)) = _
  rw [map_prod]
  simp only [map_pow, Subgroup.subtype_apply]
  calc
    _ = ∏ o : Orbits (torusAutomorphism φ d).toEquiv,
        (scalarNorm φ d o).val ^ (if orbitLabel φ k lam hstable a d o = ⊥ then 0 else 1) := by
      apply Fintype.prod_of_injective emb emb.injective
      · intro o ho
        have hz : orbitLabel φ k lam hstable a d o = ⊥ := by
          by_contra hn
          have hc : (orbitLabel φ k lam hstable a d o).card ≠ 0 := by
            rw [orbitLabel_out] at hn ⊢
            split_ifs with hmem
            · exact (staircase_card_pos ha).ne'
            · exact (hn (if_neg hmem)).elim
          exact ho ⟨⟨o, supported_degree_bounds φ k lam hstable a d F p ψ hkp ha o hc⟩, rfl⟩
        simp [hz]
      · intro o
        rfl
    _ = ∏ x : fixedTorus φ d, x.val ^ (if pointLabel φ k lam a d x = ⊥ then 0 else 1) :=
      prod_norms_eq_points φ d (fun o => if orbitLabel φ k lam hstable a d o = ⊥ then 0 else 1)
    _ = ∏ x : coset k lam, x.val := by
      let e := toTorus φ k lam hstable F p ψ hkp (rank k a) (k_le_rank k ha)
      symm
      apply Fintype.prod_of_injective e
        (toTorus_injective φ k lam hstable F p ψ hkp (rank k a) (k_le_rank k ha))
      · intro x hx
        have hm : x.val ∉ coset k lam := by
          intro hm
          exact hx ⟨⟨x.val, hm⟩, Subtype.ext rfl⟩
        simp [pointLabel, hm]
      · intro x
        change x.val = x.val ^ (if (if x.val ∈ coset k lam then staircase a else ⊥) = ⊥ then 0 else 1)
        simp only [if_pos x.property, if_neg (staircase_ne_bot ha), pow_one]
    _ = _ := rfl

theorem supportNorm_uniform_one [Finite (fixedTorus φ (rank k 1).factorial)] :
    supportNorm L φ (rank k a).factorial (rank k a)
      (labels φ k lam hstable a F p ψ hkp ha) =
      uniformProduct F L p ψ φ k hkp lam 1 Nat.one_pos hstable := by
  apply Subtype.ext
  rw [supportNorm_uniform_val F L p ψ φ k hkp lam a ha hstable]
  change _ = (lam ^ k * (-1 : Lˣ) ^ (k-1)) ^ (staircase 1).card
  rw [StaircaseDimensionR3.staircase_card_eq]
  simpa using SourceUniformEigenvalueProductR6.eigenvalueProduct_source k F p ψ hkp lam

end Feit.SourceUniformSupportScalarR6
