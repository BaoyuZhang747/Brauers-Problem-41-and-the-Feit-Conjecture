import Feit.SourceScalarCentralWeightR6
import Feit.SourceUniformEigenvalueProductR6

/-! Regroup the actual uniform scalar coset into its genuine minimal
Frobenius orbits. The source central weight is the same-psi pairing with
the product of the actual eigenvalues, each repeated by the staircase size.
The original lambda is retained; no normalization or character value is assumed. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUniformCentralWeightR6
open Function BoundedPermutationOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteTorusDualOrbitsR3 FiniteTorusNormR3 SourceScalarCentralWeightR6
open SourceScalarDualOrbitsR5 SourceScalarDeterminantBridgeR5
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 StaircaseYoungDiagramsR2

section Fiber
variable {L : Type*} [Field L] (φ : MulAut Lˣ) (m : ℕ)
  [Finite (fixedTorus φ m)]
local instance : Fintype (fixedTorus φ m) := Fintype.ofFinite _
local instance : Fintype (Orbits (torusAutomorphism φ m).toEquiv) := Fintype.ofFinite _

theorem prod_fiber_eq_scalarNorm (o : Orbits (torusAutomorphism φ m).toEquiv) :
    (∏ x : {s : fixedTorus φ m // Quotient.mk _ s = o}, x.val.val) =
      (scalarNorm φ m o).val := by
  classical
  rw [scalarNorm_out]
  change _ = normProduct φ (minimalPeriod φ o.out.val) o.out.val
  calc
    _ = ∏ i : Fin (minimalPeriod (torusAutomorphism φ m) o.out),
        ((torusAutomorphism φ m ^ i.val) o.out).val :=
      (Fintype.prod_equiv (ScalarOrbitNormProductR5.orbitFinEquiv
        (torusAutomorphism φ m) o) _ _ (fun _ => rfl)).symm
    _ = ∏ i : Fin (minimalPeriod (torusAutomorphism φ m) o.out),
        (φ ^ i.val) o.out.val := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [aut_pow_apply, torusAutomorphism_iterate_val]
    _ = _ := by
      have hp : minimalPeriod (torusAutomorphism φ m) o.out =
          minimalPeriod φ o.out.val := torus_minimalPeriod φ m o.out
      rw [hp]
      simpa only [normProduct] using
        (Fin.prod_univ_eq_prod_range (fun i => (φ ^ i) o.out.val)
          (minimalPeriod φ o.out.val))

theorem prod_norms_eq_points (f : Orbits (torusAutomorphism φ m).toEquiv → ℕ) :
    (∏ o, (scalarNorm φ m o).val ^ f o) =
      ∏ x : fixedTorus φ m, x.val ^ f (Quotient.mk _ x) := by
  classical
  calc
    _ = ∏ o : Orbits (torusAutomorphism φ m).toEquiv,
        ∏ x : {s : fixedTorus φ m // Quotient.mk _ s = o},
          x.val.val ^ f (Quotient.mk _ x.val) := by
      apply Finset.prod_congr rfl
      intro o _
      rw [← prod_fiber_eq_scalarNorm, ← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro x _
      rw [x.property]
    _ = _ := Fintype.prod_fiberwise
      (fun x : fixedTorus φ m => (Quotient.mk _ x : Orbits (torusAutomorphism φ m).toEquiv))
      (fun x => x.val ^ f (Quotient.mk _ x))

end Fiber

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

theorem weightedNorm_uniform_val :
    (weightedNorm L φ (rank k a).factorial (rank k a)
      (labels φ k lam hstable a F p ψ hkp ha)).val =
      SourceUniformEigenvalueProductR6.eigenvalueProduct k lam ^ (staircase a).card := by
  classical
  let d := (rank k a).factorial
  let emb : BoundedOrbits (torusAutomorphism φ d).toEquiv (rank k a) ↪
      Orbits (torusAutomorphism φ d).toEquiv := ⟨Subtype.val, Subtype.val_injective⟩
  change (fixedTorus φ 1).subtype
    (∏ o : BoundedOrbits (torusAutomorphism φ d).toEquiv (rank k a),
      scalarNorm φ d o.val ^ (orbitLabel φ k lam hstable a d o.val).card) = _
  rw [map_prod]
  simp only [map_pow, Subgroup.subtype_apply]
  calc
    _ = ∏ o : Orbits (torusAutomorphism φ d).toEquiv,
        (scalarNorm φ d o).val ^ (orbitLabel φ k lam hstable a d o).card := by
      apply Fintype.prod_of_injective emb emb.injective
      · intro o ho
        have hz : (orbitLabel φ k lam hstable a d o).card = 0 := by
          by_contra hn
          exact ho ⟨⟨o, supported_degree_bounds φ k lam hstable a d F p ψ hkp ha o hn⟩, rfl⟩
        rw [hz, pow_zero]
      · intro o
        rfl
    _ = ∏ x : fixedTorus φ d, x.val ^ (pointLabel φ k lam a d x).card :=
      prod_norms_eq_points φ d (fun o => (orbitLabel φ k lam hstable a d o).card)
    _ = ∏ x : coset k lam, x.val ^ (staircase a).card := by
      let e := toTorus φ k lam hstable F p ψ hkp (rank k a) (k_le_rank k ha)
      symm
      apply Fintype.prod_of_injective e
        (toTorus_injective φ k lam hstable F p ψ hkp (rank k a) (k_le_rank k ha))
      · intro x hx
        have hm : x.val ∉ coset k lam := by
          intro hm
          exact hx ⟨⟨x.val, hm⟩, Subtype.ext rfl⟩
        simp only [pointLabel, if_neg hm]
        exact pow_zero _
      · intro x
        change x.val ^ (staircase a).card =
          x.val ^ (if x.val ∈ coset k lam then staircase a else ⊥).card
        rw [if_pos x.property]
    _ = _ := Finset.prod_pow _ _ _

theorem weightedNorm_uniform_source :
    (weightedNorm L φ (rank k a).factorial (rank k a)
      (labels φ k lam hstable a F p ψ hkp ha)).val =
      (lam ^ k * (-1 : Lˣ) ^ (k - 1)) ^ (staircase a).card := by
  rw [weightedNorm_uniform_val F L p ψ φ k hkp lam a ha hstable,
    SourceUniformEigenvalueProductR6.eigenvalueProduct_source k F p ψ hkp lam]

/-- The literal eigenvalue product lies in the degree-one torus, derived
from its equality with the product of actual orbit norms. -/
def uniformProduct : fixedTorus φ 1 :=
  ⟨(lam ^ k * (-1 : Lˣ) ^ (k - 1)) ^ (staircase a).card, by
    rw [← weightedNorm_uniform_source F L p ψ φ k hkp lam a ha hstable]
    exact (weightedNorm L φ (rank k a).factorial (rank k a)
      (labels φ k lam hstable a F p ψ hkp ha)).property⟩

variable [IsAlgClosed L] (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQzero : (Q : L) = 0)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)

theorem centralWeight_uniform :
    ∀ c : fixedTorus φ 1,
    FiniteDualScalarExpressionsR6.centralWeight L φ Q hφ hQ
      (rank k a).factorial (Nat.factorial_pos _) (rank k a) c
      (labelsEquiv F L p ψ φ Q hφ hQzero (rank k a).factorial (Nat.factorial_pos _) (rank k a)
        (labels φ k lam hstable a F p ψ hkp ha)) =
      (dualCharacter F L p ψ φ Q hφ hQzero 1 Nat.one_pos
        (uniformProduct F L p ψ φ k hkp lam a ha hstable) c : ℂ) := by
  intro c
  rw [centralWeight_eq_weightedNorm F L p ψ φ Q hφ hQzero hQ]
  congr 2
  apply congrArg (dualCharacter F L p ψ φ Q hφ hQzero 1 Nat.one_pos)
  apply Subtype.ext
  exact weightedNorm_uniform_source F L p ψ φ k hkp lam a ha hstable

end Feit.SourceUniformCentralWeightR6
