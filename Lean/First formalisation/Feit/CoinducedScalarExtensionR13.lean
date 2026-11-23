import Feit.CoinducedCoordinateEquationsR13

/-! Scalar extension of the actual finite coinduced carrier, with its literal
pure-tensor values and right action. The lower representation is already over K. -/
noncomputable section
open scoped TensorProduct
namespace Feit.CoinducedScalarExtensionR13
open CoinducedCoordinateEquationsR13

variable {K L G H I : Type*} [Field K] [Field L] [Algebra K L]
  [Monoid G] [Monoid H] [Fintype G] [Fintype H] [Fintype I] [DecidableEq I]
  (φ : G →* H) (ρ : Representation K G (I → K))

theorem coordinate_apply (g : G) (v : I → K) :
    coordinateScalarExtension (algebraMap K L) ρ g
        (fun i => algebraMap K L (v i)) =
      fun i => algebraMap K L (ρ g v i) := by
  change Matrix.mulVec ((LinearMap.toMatrix' (ρ g)).map (algebraMap K L))
    (fun i => algebraMap K L (v i)) = _
  funext i
  exact (RingHom.map_mulVec (algebraMap K L) (LinearMap.toMatrix' (ρ g)) v i).symm.trans
    (congrArg (algebraMap K L) (congrFun (LinearMap.toMatrix'_mulVec (ρ g) v) i))

theorem equations_map (f : (H × I) → K) :
    equations φ (coordinateScalarExtension (algebraMap K L) ρ)
        (fun p => algebraMap K L (f p)) =
      fun p => algebraMap K L (equations φ ρ f p) := by
  funext p
  change algebraMap K L (f (φ p.1 * p.2.1, p.2.2)) -
    coordinateScalarExtension (algebraMap K L) ρ p.1
      (fun i => algebraMap K L (f (p.2.1, i))) p.2.2 = _
  rw [coordinate_apply]
  exact (map_sub (algebraMap K L) (f (φ p.1 * p.2.1, p.2.2))
    (ρ p.1 (fun i => f (p.2.1, i)) p.2.2)).symm

def baseChangeEquiv : L ⊗[K] Representation.coindV φ ρ ≃ₗ[L]
    Representation.coindV φ (coordinateScalarExtension (algebraMap K L) ρ) :=
  ((coindKernelEquiv φ ρ).baseChange K L _ _).trans
    ((finiteEquationsKernelBaseChangeEquiv (equations φ ρ)
      (equations φ (coordinateScalarExtension (algebraMap K L) ρ))
      (equations_map φ ρ)).trans
      (coindKernelEquiv φ (coordinateScalarExtension (algebraMap K L) ρ)).symm)

theorem baseChangeEquiv_tmul (a : L) (f : Representation.coindV φ ρ) (h : H) (i : I) :
    (baseChangeEquiv φ ρ (TensorProduct.tmul K a f)).val h i =
      a * algebraMap K L (f.val h i) := by
  classical
  simp [baseChangeEquiv, coindKernelEquiv, finiteEquationsKernelBaseChangeEquiv,
    kernelEquivOfCommuting, LinearEquiv.baseChange_tmul, LinearEquiv.trans_apply]
  change (TensorProduct.piScalarRight K L L (H × I)
    (TensorProduct.tmul K a (fun p : H × I => f.val p.1 p.2))) (h, i) = _
  simp [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    Algebra.smul_def, mul_comm]

theorem baseChangeEquiv_right (h : H) (t : L ⊗[K] Representation.coindV φ ρ) :
    baseChangeEquiv φ ρ ((Representation.coind φ ρ h).baseChange L t) =
      Representation.coind φ (coordinateScalarExtension (algebraMap K L) ρ) h
        (baseChangeEquiv φ ρ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a f =>
      apply Subtype.ext
      funext x i
      rw [LinearMap.baseChange_tmul, baseChangeEquiv_tmul]
      change a * algebraMap K L (f.val (x * h) i) =
        (baseChangeEquiv φ ρ (TensorProduct.tmul K a f)).val (x * h) i
      exact (baseChangeEquiv_tmul φ ρ a f (x * h) i).symm
  | add x y hx hy => simp only [map_add, hx, hy]

end Feit.CoinducedScalarExtensionR13
