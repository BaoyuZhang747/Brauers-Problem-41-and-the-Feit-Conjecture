import Feit.CliffordScalarExtension
import Feit.ScalarExtensionEvaluation

/-!
# The Clifford Hom action commutes with coefficient extension

The explicit Hom base-change equivalence sends the base change of the actual
operator `h ↦ W(g) h P(g)⁻¹` to that same operator on coefficient-extended
representations. Both the full-group and genuine quotient actions are covered.
-/

noncomputable section
open scoped TensorProduct

namespace Feit

variable {K L G m n : Type*} [Field K] [Field L] [Algebra K L]
  [Group G] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {N : Subgroup G} [N.Normal] [Fintype N]
  {ρ : Representation K N (m → K)} (P : CliffordHom.Extension N ρ)
  (W : Representation K G (n → K))

/-- The inverse of the mapped projective operator acts on mapped vectors
by the mapped inverse operator. -/
theorem extendScalars_projective_symm_apply_map (g : G) (x : m → K) :
    ((P.extendScalars (algebraMap K L)).projective g).symm
        (fun i => algebraMap K L (x i)) =
      fun i => algebraMap K L ((P.projective g).symm x i) :=
  coordinateEndScalarExtension_apply_map (algebraMap K L)
    (P.projective g).symm.toLinearMap x

set_option backward.isDefEq.respectTransparency false in
/-- Pure-tensor action compatibility, evaluated on vectors over the smaller
coefficient field. -/
theorem explicitHomScalarExtensionEquiv_action_tmul_apply
    (g : G) (a : L) (f : Representation.IntertwiningMap ρ (W.comp N.subtype))
    (x : m → K) :
    explicitHomScalarExtensionEquiv (L := L) ρ (W.comp N.subtype)
        (TensorProduct.tmul K a (P.action W g f)) (fun i => algebraMap K L (x i)) =
      (P.extendScalars (algebraMap K L)).action
        (coordinateScalarExtension (algebraMap K L) W) g
        (explicitHomScalarExtensionEquiv (L := L) ρ (W.comp N.subtype)
          (TensorProduct.tmul K a f)) (fun i => algebraMap K L (x i)) := by
  change explicitHomScalarExtensionEquiv (L := L) ρ (W.comp N.subtype)
      (TensorProduct.tmul K a (P.action W g f)) (fun i => algebraMap K L (x i)) =
    coordinateScalarExtension (algebraMap K L) W g
      (explicitHomScalarExtensionEquiv (L := L) ρ (W.comp N.subtype)
        (TensorProduct.tmul K a f)
        (((P.extendScalars (algebraMap K L)).projective g).symm
          (fun i => algebraMap K L (x i))))
  rw [extendScalars_projective_symm_apply_map,
    explicitHomScalarExtensionEquiv_tmul_apply,
    explicitHomScalarExtensionEquiv_tmul_apply]
  change (fun i => a * algebraMap K L (W g (f ((P.projective g).symm x)) i)) =
    coordinateEndScalarExtension (algebraMap K L) (W g)
      (a • (fun i => algebraMap K L (f ((P.projective g).symm x) i)))
  rw [map_smul, coordinateEndScalarExtension_apply_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical Hom scalar-extension map intertwines the actual full-group
Clifford action on every tensor. -/
theorem explicitHomScalarExtensionEquiv_action (g : G)
    (t : L ⊗[K] Representation.IntertwiningMap ρ (W.comp N.subtype)) :
    explicitHomScalarExtensionEquiv (L := L) ρ (W.comp N.subtype)
        ((P.action W g).baseChange L t) =
      (P.extendScalars (algebraMap K L)).action
        (coordinateScalarExtension (algebraMap K L) W) g
        (explicitHomScalarExtensionEquiv (L := L) ρ (W.comp N.subtype) t) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
  | tmul a f =>
    rw [LinearMap.baseChange_tmul]
    apply Representation.IntertwiningMap.ext
    apply LinearMap.toMatrix'.injective
    apply Matrix.ext
    intro i j
    have hv : (fun k : m => algebraMap K L ((Pi.single j (1 : K) : m → K) k)) =
        (Pi.single j (1 : L) : m → L) := by
      funext k
      simp [Pi.single_apply]
    have h := explicitHomScalarExtensionEquiv_action_tmul_apply (L := L) P W g a f
      (Pi.single j 1)
    rw [hv] at h
    exact congrFun h i
  | add x y hx hy =>
    simp only [map_add, hx, hy]

/-- The same canonical compatibility for the genuine quotient action. -/
theorem explicitHomScalarExtensionEquiv_quotientAction (q : G ⧸ N)
    (t : L ⊗[K] Representation.IntertwiningMap ρ (W.comp N.subtype)) :
    explicitHomScalarExtensionEquiv (L := L) ρ (W.comp N.subtype)
        ((P.quotientAction W q).baseChange L t) =
      (P.extendScalars (algebraMap K L)).quotientAction
        (coordinateScalarExtension (algebraMap K L) W) q
        (explicitHomScalarExtensionEquiv (L := L) ρ (W.comp N.subtype) t) := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    change explicitHomScalarExtensionEquiv (L := L) ρ (W.comp N.subtype)
        ((P.quotientAction W (QuotientGroup.mk' N g)).baseChange L t) =
      (P.extendScalars (algebraMap K L)).quotientAction
        (coordinateScalarExtension (algebraMap K L) W) (QuotientGroup.mk' N g)
        (explicitHomScalarExtensionEquiv (L := L) ρ (W.comp N.subtype) t)
    rw [P.quotientAction_mk, (P.extendScalars (algebraMap K L)).quotientAction_mk]
    exact explicitHomScalarExtensionEquiv_action P W g t

end Feit
