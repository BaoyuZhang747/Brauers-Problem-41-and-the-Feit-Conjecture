import Feit.CoinducedScalarExtensionR13
import Feit.CoinducedRadicalFieldR13
import Feit.IntegralReduction

/-! The actual coinduced base-change equivalence respects the original radical
transfer. The mapped Levi and radical equations are derived from the given ones. -/
noncomputable section
open scoped TensorProduct BigOperators Classical
namespace Feit.CoinducedRadicalBaseChangeR13
open CoinducedScalarExtensionR13 CoinducedRadicalFieldR13

section Representation
variable {K F G H I : Type*} [Field K] [Field F] [Algebra K F]
  [Monoid G] [Monoid H] [Fintype G] [Fintype H] [Fintype I] [DecidableEq I]
  (φ : G →* H) (ρ : Representation K G (I → K))

def representationEquiv : Representation.Equiv
    (IntegralReduction.baseChange (k := F) (Representation.coind φ ρ))
    (Representation.coind φ (coordinateScalarExtension (algebraMap K F) ρ)) where
  toLinearEquiv := baseChangeEquiv φ ρ
  isIntertwining' h := by
    apply LinearMap.ext
    intro t
    exact baseChangeEquiv_right φ ρ h t

theorem representationEquiv_tmul (a : F) (f : Representation.coindV φ ρ)
    (h : H) (i : I) :
    (representationEquiv φ ρ (TensorProduct.tmul K a f)).val h i =
      a * algebraMap K F (f.val h i) := baseChangeEquiv_tmul φ ρ a f h i
end Representation

section Radical
variable {K F G I : Type*} [Field K] [Field F] [Algebra K F]
  [Group G] [Fintype G] [Fintype I] [DecidableEq I]

local instance subgroupFintype (P : Subgroup G) : Fintype P := Fintype.ofFinite _

variable (P Q M W : Subgroup G)
  (ρP : Representation K P (I → K)) (ρQ : Representation K Q (I → K))
  (hMP : M ≤ P) (hMQ : M ≤ Q) (hWQ : W ≤ Q)
  (hnorm : M ≤ Subgroup.normalizer (W : Set G))
  (hfactor : ∀ q : Q, ∃ m : M, ∃ w : W, (q : G) = (m : G) * (w : G))
  (hcommon : ∀ m : M, ρP (Subgroup.inclusion hMP m) =
    ρQ (Subgroup.inclusion hMQ m))
  (hkernel : ∀ w : W, ρQ (Subgroup.inclusion hWQ w) = 1)

include hcommon in
theorem mapped_common (m : M) :
    coordinateScalarExtension (algebraMap K F) ρP (Subgroup.inclusion hMP m) =
      coordinateScalarExtension (algebraMap K F) ρQ (Subgroup.inclusion hMQ m) := by
  change Matrix.toLin' ((LinearMap.toMatrix' (ρP (Subgroup.inclusion hMP m))).map
      (algebraMap K F)) = Matrix.toLin'
    ((LinearMap.toMatrix' (ρQ (Subgroup.inclusion hMQ m))).map (algebraMap K F))
  rw [hcommon]

include hkernel in
theorem mapped_kernel (w : W) :
    coordinateScalarExtension (algebraMap K F) ρQ (Subgroup.inclusion hWQ w) = 1 := by
  change Matrix.toLin' ((LinearMap.toMatrix' (ρQ (Subgroup.inclusion hWQ w))).map
    (algebraMap K F)) = 1
  rw [hkernel]
  simp only [LinearMap.toMatrix'_one, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.toLin'_one]
  rfl

local notation "TP" => transfer P Q M W ρP ρQ hMP hMQ hWQ hnorm hfactor hcommon hkernel
local notation "TF" => transfer P Q M W
  (coordinateScalarExtension (algebraMap K F) ρP)
  (coordinateScalarExtension (algebraMap K F) ρQ) hMP hMQ hWQ hnorm hfactor
  (mapped_common P Q M ρP ρQ hMP hMQ hcommon)
  (mapped_kernel Q W ρQ hWQ hkernel)

theorem transfer_natural (t : F ⊗[K] Representation.coindV P.subtype ρP) :
    baseChangeEquiv Q.subtype ρQ
      ((Representation.IntertwiningMap.toLinearMap TP).baseChange F t) =
      TF (baseChangeEquiv P.subtype ρP t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a f =>
      apply Subtype.ext
      funext x i
      rw [LinearMap.baseChange_tmul, baseChangeEquiv_tmul]
      simp only [Representation.IntertwiningMap.toLinearMap_apply,
        transfer_apply, Finset.sum_apply, map_sum,
        Finset.mul_sum, baseChangeEquiv_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

end Radical
end Feit.CoinducedRadicalBaseChangeR13
