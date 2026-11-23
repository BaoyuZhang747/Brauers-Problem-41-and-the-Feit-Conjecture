import Feit.CoinducedCoefficientTransportR13
import Feit.CoinducedScalarExtensionR13

/-! The actual inverse-pullback operator commutes with canonical coinduced
scalar extension. Its mapped covariance is derived from the original equation. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CoinducedTransportBaseChangeR13
open CoinducedScalarExtensionR13
open CoinducedAutomorphismTransportR13 (subgroupEquiv)

variable {K F I : Type*} [Field K] [Field F] [Algebra K F]
  [Fintype I] [DecidableEq I]

def operator (q : Module.End K (I → K)) : Module.End F (I → F) :=
  Matrix.toLin' ((LinearMap.toMatrix' q).map (algebraMap K F))

theorem operator_apply (q : Module.End K (I → K)) (v : I → K) :
    operator (F := F) q (fun i => algebraMap K F (v i)) =
      fun i => algebraMap K F (q v i) := by
  change Matrix.mulVec ((LinearMap.toMatrix' q).map (algebraMap K F))
    (fun i => algebraMap K F (v i)) = _
  funext i
  exact (RingHom.map_mulVec (algebraMap K F) (LinearMap.toMatrix' q) v i).symm.trans
    (congrArg (algebraMap K F) (congrFun (LinearMap.toMatrix'_mulVec q v) i))

variable {G : Type*} [Group G] [Fintype G]
local instance subgroupFintype (P : Subgroup G) : Fintype P := Fintype.ofFinite _

variable (a : MulAut G) (P Q : Subgroup G) (hPQ : P.map a.toMonoidHom = Q)
  (ρP : Representation K P (I → K)) (ρQ : Representation K Q (I → K))
  (q : Module.End K (I → K))
  (hq : ∀ (p : P) (v : I → K), q (ρP p v) =
    ρQ (subgroupEquiv a P Q hPQ p) (q v))

include hq in
theorem mapped_covariance (p : P) (v : I → F) :
    operator q (coordinateScalarExtension (algebraMap K F) ρP p v) =
      coordinateScalarExtension (algebraMap K F) ρQ
        (subgroupEquiv a P Q hPQ p) (operator q v) := by
  have hlin : q.comp (ρP p) = (ρQ (subgroupEquiv a P Q hPQ p)).comp q :=
    LinearMap.ext (hq p)
  have hmat := congrArg
    (fun f : Module.End K (I → K) => (LinearMap.toMatrix' f).map (algebraMap K F)) hlin
  simp only [LinearMap.toMatrix'_comp, Matrix.map_mul] at hmat
  have hF : (operator (F := F) q).comp
      (coordinateScalarExtension (algebraMap K F) ρP p) =
      (coordinateScalarExtension (algebraMap K F) ρQ
        (subgroupEquiv a P Q hPQ p)).comp (operator (F := F) q) := by
    apply LinearMap.toMatrix'.injective
    simpa only [LinearMap.toMatrix'_comp, operator, LinearMap.toMatrix'_toLin',
      toMatrix_coordinateScalarExtension] using hmat
  exact congrArg (fun f : Module.End F (I → F) => f v) hF

theorem transport_natural (t : F ⊗[K] Representation.coindV P.subtype ρP) :
    baseChangeEquiv Q.subtype ρQ
      ((CoinducedCoefficientTransportR13.map a P Q hPQ ρP ρQ q hq).baseChange F t) =
      CoinducedCoefficientTransportR13.map a P Q hPQ
        (coordinateScalarExtension (algebraMap K F) ρP)
        (coordinateScalarExtension (algebraMap K F) ρQ)
        (operator q) (mapped_covariance a P Q hPQ ρP ρQ q hq)
        (baseChangeEquiv P.subtype ρP t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul s f =>
      apply Subtype.ext
      funext x i
      rw [LinearMap.baseChange_tmul, baseChangeEquiv_tmul]
      change s * algebraMap K F (q (f.val (a.symm x)) i) =
        operator q ((baseChangeEquiv P.subtype ρP (TensorProduct.tmul K s f)).val
          (a.symm x)) i
      have hv : (baseChangeEquiv P.subtype ρP (TensorProduct.tmul K s f)).val
          (a.symm x) = s • (fun j => algebraMap K F (f.val (a.symm x) j)) := by
        funext j
        exact baseChangeEquiv_tmul P.subtype ρP s f (a.symm x) j
      rw [hv, map_smul, operator_apply]
      rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Feit.CoinducedTransportBaseChangeR13
