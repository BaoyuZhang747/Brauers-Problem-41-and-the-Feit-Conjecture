import Feit.CoinducedSupportEvaluationR16
import Feit.FiniteIndexInductionEquiv

/-! Extend an actual subgroup intertwiner from the supported inducing vectors.
The tensor-coinvariant formula and the finite-index inverse are explicit;
no kernel extension or spanning conclusion is assumed. -/
noncomputable section
namespace Feit.CoinducedSupportedExtensionR16
open Representation CoinductionSupport CoinducedSupportEvaluationR16
open scoped TensorProduct

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (P : Subgroup G) (X : Representation K P V) (Y : Representation K G W)

def inductionMap (F : IntertwiningMap X (Y.comp P.subtype)) :
    IntertwiningMap (ind P.subtype X) Y where
  toLinearMap := Coinvariants.lift _
    (TensorProduct.lift <| (Finsupp.lift _ _ _ fun g =>
      Y g⁻¹ ∘ₗ F.toLinearMap) ∘ₗ (MonoidAlgebra.coeffLinearEquiv K).toLinearMap)
    fun p => by
      ext g v
      simp only [LinearMap.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply]
      have hF : F (X p v) = Y (p : G) (F v) :=
        LinearMap.congr_fun (F.isIntertwining' p) v
      simp [Representation.ofMulAction_single, mul_inv_rev, Module.End.mul_apply, hF]
  isIntertwining' g := by
    ext h v
    simp [mul_inv_rev, Module.End.mul_apply]

@[simp] theorem inductionMap_mk (F : IntertwiningMap X (Y.comp P.subtype))
    (g : G) (v : V) :
    inductionMap P X Y F (IndV.mk P.subtype X g v) = Y g⁻¹ (F v) := by
  simp [inductionMap]

variable [P.FiniteIndex]

def extend (F : IntertwiningMap X (Y.comp P.subtype)) :
    IntertwiningMap (coind P.subtype X) Y :=
  (inductionMap P X Y F).comp
    (FiniteIndexInductionEquiv.equiv P X).symm.toIntertwiningMap

@[simp] theorem extend_supportedUnit (F : IntertwiningMap X (Y.comp P.subtype))
    (v : V) : extend P X Y F (supportedUnit P X v) = F v := by
  classical
  have he : FiniteIndexInductionEquiv.equiv P X (IndV.mk P.subtype X 1 v) =
      supportedUnit P X v := by
    change Rep.indToCoind (Rep.of X) (IndV.mk P.subtype X 1 v) = _
    simpa only [inv_one, map_one, Module.End.one_apply] using
      (CoinducedSupportEvaluationR16.indToCoind_mk P X (1 : G) v)
  have hi : (FiniteIndexInductionEquiv.equiv P X).symm (supportedUnit P X v) =
      IndV.mk P.subtype X 1 v := by
    rw [← he]
    exact (FiniteIndexInductionEquiv.equiv P X).symm_apply_apply _
  change inductionMap P X Y F
    ((FiniteIndexInductionEquiv.equiv P X).symm (supportedUnit P X v)) = F v
  rw [hi, inductionMap_mk]
  simp

theorem extend_unique (F : IntertwiningMap X (Y.comp P.subtype))
    (A : IntertwiningMap (coind P.subtype X) Y)
    (hA : ∀ v, A (supportedUnit P X v) = F v) : extend P X Y F = A := by
  apply hom_ext_supportedUnit P X Y
  intro v
  exact (extend_supportedUnit P X Y F v).trans (hA v).symm

end Feit.CoinducedSupportedExtensionR16
