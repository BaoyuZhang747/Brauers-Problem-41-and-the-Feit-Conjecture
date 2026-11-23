import Feit.CliffordMultiplicityCoordinates
import Feit.CliffordHomScalarExtension

/-!
# Irreducibility of the recovered coefficient matrices

The canonical Hom base-change equivalence and a chosen coefficient-field
basis identify the mapped matrices with the actual complex Clifford Hom
action. Their projective irreducibility follows from that of the prescribed
ordinary complex representation, without a parameter-irreducibility premise.
-/

noncomputable section
open scoped TensorProduct

namespace Feit

section Coordinates
variable {K L M ι : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup M] [Module K M] [Fintype ι] [DecidableEq ι]

/-- A finite coordinate system extends canonically to the larger field. -/
def scalarCoordinates (e : M ≃ₗ[K] (ι → K)) : (L ⊗[K] M) ≃ₗ[L] (ι → L) :=
  (e.baseChange K L M (ι → K)).trans (TensorProduct.piScalarRight K L L ι)

/-- Coordinate conjugation commutes with coefficient extension. -/
theorem scalarCoordinates_action (e : M ≃ₗ[K] (ι → K)) (A : Module.End K M)
    (t : L ⊗[K] M) :
    scalarCoordinates e (A.baseChange L t) =
      coordinateEndScalarExtension (algebraMap K L) (e.conjAlgEquiv K A)
        (scalarCoordinates e t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    change (fun i => (e (A x) i) • a) =
      coordinateEndScalarExtension (algebraMap K L) (e.conjAlgEquiv K A)
        (fun i => (e x i) • a)
    have hv : (fun i => (e x i) • a) = a • (fun i => algebraMap K L (e x i)) := by
      ext i
      simp [Algebra.smul_def, mul_comm]
    rw [hv, map_smul, coordinateEndScalarExtension_apply_map]
    ext i
    simp [LinearEquiv.conjAlgEquiv_apply, Algebra.smul_def, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

end Coordinates

namespace CliffordHom.Extension
variable {K L G m n : Type*} [Field K] [Field L] [Algebra K L]
  [Group G] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {N : Subgroup G} [N.Normal] [Fintype N]
  {ρ : Representation K N (m → K)} (P : CliffordHom.Extension N ρ)
  (W : Representation K G (n → K))

/-- The coefficient-field basis becomes a basis of the actual extended Hom. -/
def extendedMultiplicityCoordinates :
    Representation.IntertwiningMap (coordinateScalarExtension (algebraMap K L) ρ)
      ((coordinateScalarExtension (algebraMap K L) W).comp N.subtype) ≃ₗ[L]
      (Fin (multiplicityDimension (ρ := ρ) W) → L) :=
  (explicitHomScalarExtensionEquiv (L := L) ρ (W.comp N.subtype)).symm.trans
    (scalarCoordinates (multiplicityCoordinates W))

/-- Actual mapped parameter operators in the extended coordinate space. -/
def mappedCoordinateOperators (φ : K →+* L) : G ⧸ N →
    (Module.End L (Fin (multiplicityDimension (ρ := ρ) W) → L))ˣ :=
  fun q => Units.map (coordinateEndScalarExtension φ).toMonoidHom
    ((P.coordinateParameter W).operators q)

/-- The extended coordinate system intertwines the genuine quotient actions. -/
theorem extendedMultiplicityCoordinates_action (q : G ⧸ N)
    (f : Representation.IntertwiningMap (coordinateScalarExtension (algebraMap K L) ρ)
      ((coordinateScalarExtension (algebraMap K L) W).comp N.subtype)) :
    extendedMultiplicityCoordinates (L := L) W
        ((P.extendScalars (algebraMap K L)).quotientAction
          (coordinateScalarExtension (algebraMap K L) W) q f) =
      (P.mappedCoordinateOperators W (algebraMap K L) q : Module.End L _)
        (extendedMultiplicityCoordinates (L := L) W f) := by
  obtain ⟨t, rfl⟩ := (explicitHomScalarExtensionEquiv (L := L) ρ
    (W.comp N.subtype)).surjective f
  rw [← explicitHomScalarExtensionEquiv_quotientAction P W q t]
  change scalarCoordinates (multiplicityCoordinates W)
      ((explicitHomScalarExtensionEquiv (L := L) ρ (W.comp N.subtype)).symm
        (explicitHomScalarExtensionEquiv (L := L) ρ (W.comp N.subtype)
          ((P.quotientAction W q).baseChange L t))) =
    coordinateEndScalarExtension (algebraMap K L)
      ((multiplicityCoordinates W).conjAlgEquiv K (P.quotientAction W q))
      (scalarCoordinates (multiplicityCoordinates W)
        ((explicitHomScalarExtensionEquiv (L := L) ρ (W.comp N.subtype)).symm
          (explicitHomScalarExtensionEquiv (L := L) ρ (W.comp N.subtype) t)))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact scalarCoordinates_action (multiplicityCoordinates W) (P.quotientAction W q) t

end CliffordHom.Extension

namespace CliffordHom.Extension
variable {K G m n : Type*} [Field K] [Group G] [Finite G]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {N : Subgroup G} [N.Normal] {ρ : Representation K N (m → K)}
  (φ : K →+* ℂ) (P : CliffordHom.Extension N ρ)
  (W : Representation K G (n → K))
  [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]
  [Representation.IsIrreducible (coordinateScalarExtension φ W)]
  (hAbove : ∃ f : Representation.IntertwiningMap (coordinateScalarExtension φ ρ)
    ((coordinateScalarExtension φ W).comp N.subtype), f ≠ 0)

include hAbove in
/-- The mapped matrices from the actual coefficient Hom basis are projectively
irreducible, by ordinary irreducibility and the proved Hom scalar-extension map. -/
theorem mappedCoordinateOperators_irreducible :
    IsProjectivelyIrreducible (P.mappedCoordinateOperators W φ) := by
  classical
  let : Algebra K ℂ := φ.toAlgebra
  let : Fintype N := Fintype.ofFinite N
  let e := extendedMultiplicityCoordinates (L := ℂ) (ρ := ρ) W
  apply CliffordHom.projectivelyIrreducible_of_equiv e.symm
    (C := (P.extendScalars φ).quotientUnit (coordinateScalarExtension φ W))
  · intro q x
    apply e.injective
    change e (e.symm ((P.mappedCoordinateOperators W φ q : Module.End ℂ _) x)) =
      e ((P.extendScalars φ).quotientAction (coordinateScalarExtension φ W) q
        (e.symm x))
    simp only [LinearEquiv.apply_symm_apply]
    have h := (P.extendedMultiplicityCoordinates_action (L := ℂ) W q (e.symm x)).symm
    change (P.mappedCoordinateOperators W φ q : Module.End ℂ _) (e (e.symm x)) =
      e ((P.extendScalars φ).quotientAction (coordinateScalarExtension φ W) q
        (e.symm x)) at h
    simpa only [e.apply_symm_apply] using h
  · exact (P.extendScalars φ).quotientUnit_irreducible
      (coordinateScalarExtension φ W) hAbove

include hAbove in
/-- The same statement uses literally the entrywise-mapped matrix units,
converted to linear operators by the standard matrix equivalence. -/
theorem coordinateMatrices_map_irreducible :
    IsProjectivelyIrreducible (fun q => Units.map Matrix.toLinAlgEquiv'.toMonoidHom
      (Units.map φ.mapMatrix.toMonoidHom (P.coordinateMatrices W q))) :=
  P.mappedCoordinateOperators_irreducible φ W hAbove

end CliffordHom.Extension
end Feit
