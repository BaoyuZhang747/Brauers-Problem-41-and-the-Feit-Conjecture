import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RepresentationTheory.Intertwining

/-!
# Literal integral reduction and restriction compatibility

The base-change and scalar quotient constructions are adapted from Baoyu
Zhang's ModularRep-Lean, commit 1623a626227f65670d035dbfa1170f07554ea2a8:
* packages/ModularRep/ModularRep/RepresentationScalarChange.lean,
  SHA256 4391fe96c75ab254c45cd0741590f2c58b3c7caaa82f8398d6de6457f9c3f666;
* packages/ModularRep/ModularRep/ReductionModulo.lean, algebra-map section,
  SHA256 06d8a524537d818f59e164c5d8bdbda96af71a197dbd0d26f4c2fd5d0f0a3ff2.
The Apache-2.0 license is retained in licenses/ModularRep-APACHE-2.0.txt.
Original attribution: Lean companion to Baoyu Zhang (2026), On the inductive
blockwise Alperin weight condition for type B and type C.

Changes: separate namespace; only actual integral representation and
surjective coefficient-map algebra are retained; the quotient is equipped
with its actual representation and an explicit intertwining equivalence;
acting-group restriction compatibility is proved. No decomposition map,
lattice independence, Brauer-character identity, or coefficient formula is
assumed or asserted.
-/

noncomputable section
namespace Feit.IntegralReduction

open scoped TensorProduct

variable {O k G H M : Type*} [CommRing O] [CommRing k] [Algebra O k]
variable [Monoid G] [Monoid H] [AddCommGroup M] [Module O M]

/-- Tensor reduction of a genuine integral representation. -/
def baseChange (ρ : Representation O G M) : Representation k G (k ⊗[O] M) :=
  (Module.End.baseChangeHom O k M).toMonoidHom.comp ρ

@[simp] theorem baseChange_tmul (ρ : Representation O G M) (g : G) (a : k) (m : M) :
    baseChange (k := k) ρ g (a ⊗ₜ[O] m) = a ⊗ₜ[O] ρ g m := rfl

/-- Reduction and actual acting-group restriction commute literally. -/
theorem baseChange_comp (ρ : Representation O G M) (j : H →* G) :
    baseChange (k := k) (ρ.comp j) = (baseChange (k := k) ρ).comp j := rfl

abbrev kernelSMul : Submodule O M :=
  RingHom.ker (algebraMap O k) • (⊤ : Submodule O M)

private def firstIso (hf : Function.Surjective (algebraMap O k)) :
    (O ⧸ RingHom.ker (algebraMap O k)) ≃ₐ[O] k :=
  Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId O k) hf

@[instance_reducible] def quotientModule
    (hf : Function.Surjective (algebraMap O k)) :
    Module k (M ⧸ kernelSMul (O := O) (k := k) (M := M)) :=
  Module.compHom _ (firstIso hf).symm.toRingEquiv.toRingHom

theorem quotientIsScalarTower (hf : Function.Surjective (algebraMap O k)) :
    letI := quotientModule (M := M) hf
    IsScalarTower O k (M ⧸ kernelSMul (O := O) (k := k) (M := M)) := by
  let := quotientModule (M := M) hf
  apply IsScalarTower.of_algebraMap_smul
  intro r q
  change (firstIso hf).symm (algebraMap O k r) • q = r • q
  rw [(firstIso hf).symm.commutes]
  exact IsScalarTower.algebraMap_smul (O ⧸ RingHom.ker (algebraMap O k)) r q

/-- The actual tensor reduction is the quotient by the coefficient kernel. -/
def tensorQuotientEquiv (hf : Function.Surjective (algebraMap O k)) :
    letI := quotientModule (M := M) hf
    k ⊗[O] M ≃ₗ[k] M ⧸ kernelSMul (O := O) (k := k) (M := M) := by
  letI := quotientModule (M := M) hf
  letI := quotientIsScalarTower (M := M) hf
  let eO : k ⊗[O] M ≃ₗ[O] (O ⧸ RingHom.ker (algebraMap O k)) ⊗[O] M :=
    TensorProduct.congr (firstIso hf).symm.toLinearEquiv (LinearEquiv.refl O M)
  exact (eO.trans (TensorProduct.quotTensorEquivQuotSMul M
    (RingHom.ker (algebraMap O k)))).extendScalarsOfSurjective hf

@[simp] theorem tensorQuotientEquiv_tmul
    (hf : Function.Surjective (algebraMap O k)) (a : k) (m : M) :
    letI := quotientModule (M := M) hf
    tensorQuotientEquiv (M := M) hf (a ⊗ₜ[O] m) = a • Submodule.Quotient.mk m := by
  let := quotientModule (M := M) hf
  let := quotientIsScalarTower (M := M) hf
  obtain ⟨r, rfl⟩ := hf a
  simp [tensorQuotientEquiv, firstIso]

@[simp] theorem tensorQuotientEquiv_symm_mk
    (hf : Function.Surjective (algebraMap O k)) (m : M) :
    letI := quotientModule (M := M) hf
    (tensorQuotientEquiv (M := M) hf).symm (Submodule.Quotient.mk m) = 1 ⊗ₜ[O] m := by
  let := quotientModule (M := M) hf
  let := quotientIsScalarTower (M := M) hf
  simp [tensorQuotientEquiv, firstIso]

/-- The actual representation on the coefficient-kernel quotient. -/
def quotientRepresentation (ρ : Representation O G M)
    (hf : Function.Surjective (algebraMap O k)) :
    letI := quotientModule (M := M) hf
    Representation k G (M ⧸ kernelSMul (O := O) (k := k) (M := M)) := by
  letI := quotientModule (M := M) hf
  exact (tensorQuotientEquiv (M := M) hf).conjRingEquiv.toMonoidHom.comp (baseChange ρ)

@[simp] theorem quotientRepresentation_mk (ρ : Representation O G M)
    (hf : Function.Surjective (algebraMap O k)) (g : G) (m : M) :
    letI := quotientModule (M := M) hf
    quotientRepresentation ρ hf g (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (ρ g m) := by
  let := quotientModule (M := M) hf
  change tensorQuotientEquiv hf
    (baseChange ρ g ((tensorQuotientEquiv hf).symm (Submodule.Quotient.mk m))) = _
  rw [tensorQuotientEquiv_symm_mk, baseChange_tmul, tensorQuotientEquiv_tmul, one_smul]

def reductionEquiv (ρ : Representation O G M)
    (hf : Function.Surjective (algebraMap O k)) :
    letI := quotientModule (M := M) hf
    Representation.Equiv (baseChange (k := k) ρ) (quotientRepresentation ρ hf) := by
  letI := quotientModule (M := M) hf
  refine { __ := tensorQuotientEquiv (M := M) hf, isIntertwining' := ?_ }
  intro g
  ext x
  change tensorQuotientEquiv hf (baseChange ρ g x) =
    tensorQuotientEquiv hf (baseChange ρ g ((tensorQuotientEquiv hf).symm
      (tensorQuotientEquiv hf x)))
  rw [LinearEquiv.symm_apply_apply]

theorem quotientRepresentation_comp (ρ : Representation O G M) (j : H →* G)
    (hf : Function.Surjective (algebraMap O k)) :
    letI := quotientModule (M := M) hf
    quotientRepresentation (ρ.comp j) hf = (quotientRepresentation ρ hf).comp j := rfl

end Feit.IntegralReduction
