import Feit.WeightedUnipotentTraceCharacterR2
import Feit.WeightedUnipotentLeadingTermsR2
import Feit.OuterActions

/-! The actual trace character on U2 as a normal subgroup of U1. Its
invariance and commutator evaluations follow from the proved filtered
matrix errors. In particular [U1,U2] is killed, in every characteristic.
The radical assertion for [U1,U1] is a separate geometric consequence. -/

noncomputable section
namespace Feit.WeightedUnipotentThetaInvarianceR2
open MatrixWeightTracePairingR2 WeightedMatrixFiltrationR2
open WeightedUnipotentSubgroupsR2 WeightedTraceFunctionalR2
open WeightedUnipotentTraceCharacterR2
open scoped commutatorElement

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

abbrev first (w : n → ℤ) := unitSubgroup K w 1 (by decide)

def normalSecond (w : n → ℤ) : Subgroup (first (K := K) w) :=
  (second (K := K) w).subgroupOf (first (K := K) w)

instance normalSecond_normal (w : n → ℤ) : (normalSecond (K := K) w).Normal :=
  normal_subgroupOf w 1 2 (by decide) (by decide) (by decide)

def normalSecondEquiv (w : n → ℤ) : normalSecond (K := K) w ≃* second (K := K) w :=
  Subgroup.subgroupOfEquivOfLe
    (unitSubgroup_antitone K w 1 2 (by decide) (by decide) (by decide))

theorem commutator_mem_normalSecond (w : n → ℤ) (u v : first (K := K) w) :
    ⁅u, v⁆ ∈ normalSecond (K := K) w :=
  commutator_mem w 1 1 (by decide) (by decide) u.val v.val u.property v.property

variable (p : ℕ) [Fact p.Prime] [Finite K] [Algebra (ZMod p) K]

def normalTheta (w : n → ℤ) (D : Matrix n n K) (hD : D ∈ grade K w (-2)) :
    normalSecond (K := K) w →* ℂˣ :=
  (theta p w D hD).comp (normalSecondEquiv w).toMonoidHom

omit [Finite K] in
@[simp] theorem normalTheta_apply (w : n → ℤ) (D : Matrix n n K)
    (hD : D ∈ grade K w (-2)) (v : normalSecond (K := K) w) :
    (normalTheta p w D hD v : ℂ) = FiniteAdditiveCharacterFieldR2.primeCharacter p
      (Algebra.trace (ZMod p) K (Matrix.trace (D * ((v.val.val : Matrix n n K) - 1)))) :=
  theta_apply p w D hD (normalSecondEquiv w v)

omit [Finite K] in
theorem normalTheta_invariant (w : n → ℤ) (D : Matrix n n K)
    (hD : D ∈ grade K w (-2)) (u : first (K := K) w)
    (v : normalSecond (K := K) w) :
    normalTheta p w D hD (conjugationAction (normalSecond w) u v) =
      normalTheta p w D hD v := by
  apply Units.ext
  rw [normalTheta_apply, normalTheta_apply]
  congr 2
  change traceAgainst D
    (((u.val * v.val.val * u.val⁻¹ : (Matrix n n K)ˣ) : Matrix n n K) - 1) =
      traceAgainst D ((v.val.val : Matrix n n K) - 1)
  apply traceAgainst_eq_of_sub_mem w (-2) 3 (by decide) _ _ _ hD
  have h := conjugation_difference_mem w 1 2 (by decide)
    u.val v.val.val u.property v.property
  convert h using 1 <;> abel

omit [Finite K] in
theorem normalTheta_commutator_apply (w : n → ℤ) (D : Matrix n n K)
    (hD : D ∈ grade K w (-2)) (u v : first (K := K) w) :
    (normalTheta p w D hD ⟨⁅u, v⁆, commutator_mem_normalSecond w u v⟩ : ℂ) =
      FiniteAdditiveCharacterFieldR2.primeCharacter p (Algebra.trace (ZMod p) K
        (Matrix.trace (D *
          (((u.val : Matrix n n K) - 1) * ((v.val : Matrix n n K) - 1) -
            ((v.val : Matrix n n K) - 1) * ((u.val : Matrix n n K) - 1))))) := by
  rw [normalTheta_apply]
  congr 2
  exact traceAgainst_eq_of_sub_mem w (-2) 3 (by decide) _ _ _ hD
    (commutator_error_mem w 1 1 (by decide) (by decide) u.val v.val u.property v.property)

omit [Finite K] in
theorem normalTheta_commutator_normal (w : n → ℤ) (D : Matrix n n K)
    (hD : D ∈ grade K w (-2)) (u : first (K := K) w)
    (v : normalSecond (K := K) w) :
    normalTheta p w D hD ⟨⁅u, v.val⁆, commutator_mem_normalSecond w u v.val⟩ = 1 := by
  change theta p w D hD _ = 1
  apply theta_eq_one_of_third
  exact commutator_sub_one_mem w 1 2 (by decide) (by decide)
    u.val v.val.val u.property v.property

theorem normalTheta_order (w : n → ℤ) (D : Matrix n n K)
    (hD : D ∈ grade K w (-2)) (hD0 : D ≠ 0) : orderOf (normalTheta p w D hD) = p := by
  unfold normalTheta
  rw [ComplementQuotientLines.orderOf_comp_of_surjective _ (normalSecondEquiv w).surjective,
    theta_order p w D hD hD0]

theorem normalTheta_field (w : n → ℤ) (D : Matrix n n K)
    (hD : D ∈ grade K w (-2)) (hD0 : D ≠ 0) :
    characterField (fun v => (normalTheta p w D hD v : ℂ)) = cyclotomicField p := by
  change characterField ((fun v => (theta p w D hD v : ℂ)) ∘ normalSecondEquiv w) = _
  rw [characterField_comp_eq_of_surjective _ _ (normalSecondEquiv w).surjective,
    theta_field p w D hD hD0]

end Feit.WeightedUnipotentThetaInvarianceR2
