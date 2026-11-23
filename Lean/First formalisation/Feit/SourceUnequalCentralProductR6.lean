import Feit.SourceUnequalFirstColourScalarR6
import Feit.SourceUniformCentralWeightR6

/-! The actual weighted eigenvalue product of the unequal two-colour source.
The nested cosets are regrouped from their genuine finite Frobenius fibers.
The full product is L^A*(-L)^B; no determinant, central-character value or
class parametrization equality is assumed. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUnequalCentralProductR6
open Function BoundedPermutationOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteTorusDualOrbitsR3 SourceScalarCentralWeightR6 SourceScalarDualOrbitsR5
open SourceScalarDeterminantBridgeR5 OrdinaryUniformRootCosetR6
open FiniteSourceTwoColourTorusR6 StaircaseYoungDiagramsR2
open SourceUniformEigenvalueProductR6 SourceUniformCentralWeightR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p)
  (lam : Lˣ) (a b : ℕ) (ha : 0<a) (hb : 0<b)
  (hstable : Stable φ k lam)
  [Finite (fixedTorus φ (rank k a b).factorial)]

local instance : Fintype (fixedTorus φ (rank k a b).factorial) := Fintype.ofFinite _
local instance : Fintype (Orbits (torusAutomorphism φ (rank k a b).factorial).toEquiv) := Fintype.ofFinite _
local instance : Finite (BoundedOrbits (torusAutomorphism φ (rank k a b).factorial).toEquiv
    (rank k a b)) := Finite.of_injective Subtype.val Subtype.val_injective
local instance : Fintype (BoundedOrbits (torusAutomorphism φ (rank k a b).factorial).toEquiv
    (rank k a b)) := Fintype.ofFinite _

theorem weightedNorm_points :
    (weightedNorm L φ (rank k a b).factorial (rank k a b)
      (labels φ k lam hstable F p ψ h2kp a b ha hb)).val =
      ∏ x : fixedTorus φ (rank k a b).factorial, x.val ^ (scalarColour k lam a b x.val).card := by
  let d := (rank k a b).factorial
  let emb : BoundedOrbits (torusAutomorphism φ d).toEquiv (rank k a b) ↪
      Orbits (torusAutomorphism φ d).toEquiv := ⟨Subtype.val,Subtype.val_injective⟩
  change (fixedTorus φ 1).subtype
    (∏ o : BoundedOrbits (torusAutomorphism φ d).toEquiv (rank k a b),
      scalarNorm φ d o.val ^ (orbitLabel φ k lam hstable a b d o.val).card) = _
  rw [map_prod]
  simp only [map_pow,Subgroup.subtype_apply]
  calc
    _ = ∏ o : Orbits (torusAutomorphism φ d).toEquiv,
        (scalarNorm φ d o).val ^ (orbitLabel φ k lam hstable a b d o).card := by
      apply Fintype.prod_of_injective emb emb.injective
      · intro o ho
        have hz : (orbitLabel φ k lam hstable a b d o).card=0 := by
          by_contra hn
          exact ho ⟨⟨o,supported_degree_bounds φ k lam hstable F p ψ h2kp a b ha hb o hn⟩,rfl⟩
        rw [hz,pow_zero]
      · intro o
        rfl
    _ = ∏ x : fixedTorus φ d, x.val ^
        (orbitLabel φ k lam hstable a b d (Quotient.mk _ x)).card :=
      prod_norms_eq_points φ d (fun o => (orbitLabel φ k lam hstable a b d o).card)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro x _
      rw [orbitLabel_mk φ k lam hstable a b d ha]

include F ψ in
theorem torus_coset_product (j : ℕ) [NeZero j] (hjp : j.Coprime p)
    (hs : Stable φ j lam) (hjn : j≤rank k a b) (r : ℕ) :
    (∏ x : fixedTorus φ (rank k a b).factorial,
      x.val ^ (if x.val∈coset j lam then r else 0)) = eigenvalueProduct j lam ^ r := by
  let e := OrdinaryUniformRootCosetR6.toTorus φ j lam hs F p ψ hjp (rank k a b) hjn
  let : Fintype (coset j lam) := Fintype.ofFinite _
  calc
    _ = ∏ x : coset j lam, x.val^r := by
      symm
      apply Fintype.prod_of_injective e
        (OrdinaryUniformRootCosetR6.toTorus_injective φ j lam hs F p ψ hjp (rank k a b) hjn)
      · intro x hx
        have hm : x.val∉coset j lam := by
          intro hm
          exact hx ⟨⟨x.val,hm⟩,Subtype.ext rfl⟩
        rw [if_neg hm,pow_zero]
      · intro x
        change x.val^r=x.val^(if x.val∈coset j lam then r else 0)
        rw [if_pos x.property]
    _ = _ := Finset.prod_pow _ _ _

theorem weightedNorm_balance :
    (weightedNorm L φ (rank k a b).factorial (rank k a b)
      (labels φ k lam hstable F p ψ h2kp a b ha hb)).val *
        eigenvalueProduct k lam ^ (staircase b).card =
      eigenvalueProduct k lam ^ (staircase a).card *
        eigenvalueProduct (2*k) lam ^ (staircase b).card := by
  let : NeZero (2*k) := ⟨Nat.mul_ne_zero (by omega) (NeZero.ne k)⟩
  have hkn : k≤rank k a b := (by omega : k≤2*k).trans (two_k_le_rank k ha hb)
  rw [weightedNorm_points F L p ψ φ k h2kp lam a b ha hb hstable]
  rw [← torus_coset_product F L p ψ φ k lam a b k (small_coprime k p h2kp) hstable hkn,
    ← torus_coset_product F L p ψ φ k lam a b k (small_coprime k p h2kp) hstable hkn,
    ← torus_coset_product F L p ψ φ k lam a b (2*k) h2kp
      (largeStable φ k lam hstable) (two_k_le_rank k ha hb)]
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x _
  rw [← pow_add,← pow_add,scalarColour_card_balance]

include F ψ h2kp in
theorem double_eigenvalueProduct :
    eigenvalueProduct (2*k) lam = (-1:Lˣ) * (eigenvalueProduct k lam)^2 := by
  let : NeZero (2*k) := ⟨Nat.mul_ne_zero (by omega) (NeZero.ne k)⟩
  rw [eigenvalueProduct_source (2*k) F p ψ h2kp lam,
    eigenvalueProduct_source k F p ψ (small_coprime k p h2kp) lam]
  have ho : Odd (2*k-1) := Nat.odd_iff.mpr (by have := NeZero.pos k; omega)
  have hs : ((-1:Lˣ)^(k-1))^2=1 := by
    rw [← pow_mul, Nat.mul_comm (k-1) 2, pow_mul]
    simp
  rw [ho.neg_one_pow,mul_pow,hs,mul_one,← pow_mul,Nat.mul_comm k 2,mul_comm]

theorem weightedNorm_source :
    (weightedNorm L φ (rank k a b).factorial (rank k a b)
      (labels φ k lam hstable F p ψ h2kp a b ha hb)).val =
      eigenvalueProduct k lam ^ (staircase a).card *
        ((-1:Lˣ)*eigenvalueProduct k lam) ^ (staircase b).card := by
  apply mul_right_cancel (b := eigenvalueProduct k lam ^ (staircase b).card)
  rw [weightedNorm_balance F L p ψ φ k h2kp lam a b ha hb hstable,
    double_eigenvalueProduct F L p ψ k h2kp lam]
  simp only [mul_pow,pow_two]
  group

end Feit.SourceUnequalCentralProductR6
