import Feit.CenteredScalarNormalProductR6
import Feit.CenteredScalarCentralizerHeisenbergR6
import Feit.CenteredUnitaryScalarHeisenbergR6

/-! The genuine centralizer Heisenberg character has the product of the
degrees of the genuine characters of its actual scalar fibers.  The index
identity is derived from the constructed upper/normal group equivalences
and finite cardinalities; positive character degrees determine the square
root.  No character tensor decomposition or degree equality is supplied. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.CenteredScalarEtaDegreeProductR6

theorem subgroup_index_product {B : Type*} [Fintype B]
    {U : B → Type*} [∀ b, Group (U b)] [∀ b, Finite (U b)]
    (N : ∀ b, Subgroup (U b)) (M : Subgroup (∀ b, U b))
    (e : M ≃ (∀ b, N b)) : M.index = ∏ b, (N b).index := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos : 0 < Nat.card M)
  calc
    M.index * Nat.card M = Nat.card (∀ b, U b) := M.index_mul_card
    _ = ∏ b, Nat.card (U b) := Nat.card_pi
    _ = (∏ b, (N b).index) * Nat.card M := by
      rw [Nat.card_congr e, Nat.card_pi, ← Finset.prod_mul_distrib]
      simp only [Subgroup.index_mul_card]

open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5
open WeightedZeroGradeBlocksR3

namespace Linear
open CenteredScalarCentralizerPairR6 CenteredScalarCentralizerHeisenbergR6
variable (F : Type) [Field F] [Finite F]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)

theorem productNormal_index :
    (productNormal F lengths s₀).index =
      ∏ b : Weight (color lengths s₀),
        (CenteredUnipotentHeisenbergR2.normal F (fiberLengths lengths s₀ b)).index :=
  subgroup_index_product
    (fun b => CenteredUnipotentHeisenbergR2.normal F (fiberLengths lengths s₀ b))
    (productNormal F lengths s₀)
    (CenteredScalarNormalProductR6.Linear.normalProductEquiv F lengths s₀).toEquiv

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] (x : Fˣ) (hx : x ≠ 1)

theorem etaH_degree_product :
    (etaH F lengths s₀ p x hx).degree =
      ∏ b : Weight (color lengths s₀),
        (CenteredUnipotentHeisenbergR2.eta F (fiberLengths lengths s₀ b) p).degree := by
  have hi := FiniteHeisenbergIsomorphismR3.index_eq
    (productNormal F lengths s₀) (centralizerNormal F lengths s₀ x)
    (upperEquiv F lengths s₀ x hx) (upperEquiv_mem_normal F lengths s₀ x hx)
  have hs : (etaH F lengths s₀ p x hx).degree ^ 2 =
      (∏ b : Weight (color lengths s₀),
        (CenteredUnipotentHeisenbergR2.eta F (fiberLengths lengths s₀ b) p).degree)^2 := by
    calc
      _ = (centralizerNormal F lengths s₀ x).index := etaH_degree_sq F lengths s₀ p x hx
      _ = (productNormal F lengths s₀).index := hi.symm
      _ = ∏ b : Weight (color lengths s₀),
          (CenteredUnipotentHeisenbergR2.normal F (fiberLengths lengths s₀ b)).index :=
        productNormal_index F lengths s₀
      _ = ∏ b : Weight (color lengths s₀),
          (CenteredUnipotentHeisenbergR2.eta F (fiberLengths lengths s₀ b) p).degree^2 := by
        apply Finset.prod_congr rfl
        intro b _
        exact (CenteredUnipotentHeisenbergR2.eta_degree_sq F (fiberLengths lengths s₀ b) p).symm
      _ = _ := Finset.prod_pow _ _ _
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hs

end Linear

namespace Unitary
open CenteredUnitaryScalarPairR6 CenteredUnitaryScalarHeisenbergR6
open CenteredUnitaryScalarCentralizerR3 CenteredUnitaryScalarCentralizerR6
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)

theorem productNormal_index :
    (productNormal F K hquad lengths s₀).index =
      ∏ b : Weight (color lengths s₀),
        (CenteredUnitaryThetaRadicalR3.normal F K hquad (fiberLengths lengths s₀ b)).index := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact subgroup_index_product
    (fun b => CenteredUnitaryThetaRadicalR3.normal F K hquad (fiberLengths lengths s₀ b))
    (productNormal F K hquad lengths s₀)
    (CenteredScalarNormalProductR6.Unitary.normalProductEquiv F K hquad lengths s₀).toEquiv

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (x : normOneUnits F K hquad) (hx : x ≠ 1)

theorem etaH_degree_product :
    (etaH F K hquad lengths s₀ p x hx).degree =
      ∏ b : Weight (color lengths s₀),
        (CenteredUnitaryHeisenbergR3.eta F K hquad (fiberLengths lengths s₀ b) p).degree := by
  have hi := FiniteHeisenbergIsomorphismR3.index_eq
    (productNormal F K hquad lengths s₀) (centralizerNormal F K hquad lengths s₀ x)
    (upperEquiv F K hquad lengths s₀ x hx) (upperEquiv_mem_normal F K hquad lengths s₀ x hx)
  have hs : (etaH F K hquad lengths s₀ p x hx).degree ^ 2 =
      (∏ b : Weight (color lengths s₀),
        (CenteredUnitaryHeisenbergR3.eta F K hquad (fiberLengths lengths s₀ b) p).degree)^2 := by
    calc
      _ = (centralizerNormal F K hquad lengths s₀ x).index := etaH_degree_sq F K hquad lengths s₀ p x hx
      _ = (productNormal F K hquad lengths s₀).index := hi.symm
      _ = ∏ b : Weight (color lengths s₀),
          (CenteredUnitaryThetaRadicalR3.normal F K hquad (fiberLengths lengths s₀ b)).index :=
        productNormal_index F K hquad lengths s₀
      _ = ∏ b : Weight (color lengths s₀),
          (CenteredUnitaryHeisenbergR3.eta F K hquad (fiberLengths lengths s₀ b) p).degree^2 := by
        apply Finset.prod_congr rfl
        intro b _
        exact (CenteredUnitaryHeisenbergR3.eta_degree_sq F K hquad (fiberLengths lengths s₀ b) p).symm
      _ = _ := Finset.prod_pow _ _ _
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hs

end Unitary
end Feit.CenteredScalarEtaDegreeProductR6
