import Feit.HeckeA4OppositionUnitR19
import Feit.HeckeRationalActionRecognitionR18
import Feit.SourceHeckeCornerR2

/-! The constructed rational two-factor dictionary carries a coefficient
realization and its diagram covariance to the literal tensor action.
The labeling and one parameter anchor remain explicit; no tensor action,
matrix splitting or geometric type identification is assumed. -/
noncomputable section
open scoped TensorProduct
namespace Feit.HeckeA4PairRationalActionR19
open CoxeterHeckePresentationR2 HeckeA4PairDecompositionR19

variable (K : Type*) [Field K] [CharZero K] {ι G V : Type*}
  [Group G] [AddCommGroup V] [Module K V]
  (M : CoxeterMatrix ι) (param : ι → ℚ)
  (tau : Equiv.Perm ι)
  (hM : ∀ i j, M (tau i) (tau j) = M i j)
  (hp : ∀ i, param (tau i) = param i)

theorem coefficientMap_diagram (x : CoxeterHeckePresentationR2.Algebra ℚ M param) :
    HeckeDiagramAutomorphismR18.automorphism K M
        (fun i => algebraMap ℚ K (param i)) tau hM
        (fun i => congrArg (algebraMap ℚ K) (hp i))
        (HeckeScalarExtensionR18.coefficientMap ℚ K M param x) =
      HeckeScalarExtensionR18.coefficientMap ℚ K M param
        (HeckeDiagramAutomorphismR18.automorphism ℚ M param tau hM hp x) := by
  let c := HeckeScalarExtensionR18.coefficientMap ℚ K M param
  let dK := HeckeDiagramAutomorphismR18.automorphism K M
    (fun i => algebraMap ℚ K (param i)) tau hM
    (fun i => congrArg (algebraMap ℚ K) (hp i))
  let dQ := HeckeDiagramAutomorphismR18.automorphism ℚ M param tau hM hp
  have heq : (dK.toAlgHom.restrictScalars ℚ).comp c = c.comp dQ.toAlgHom := by
    apply CoxeterHeckePresentationR2.hom_ext ℚ M param
    intro i
    change dK (c (generator ℚ M param i)) = c (dQ (generator ℚ M param i))
    simp only [c, dK, dQ, HeckeScalarExtensionR18.coefficientMap_generator,
      HeckeDiagramAutomorphismR18.automorphism_generator]
  exact AlgHom.congr_fun heq x

variable (rho : Representation K G V)
  (Psi : CoxeterHeckePresentationR2.Algebra K M
    (fun i => algebraMap ℚ K (param i)) ≃ₐ[K] Representation.IntertwiningMap rho rho)

def tensorRealization (q : ℚ)
    (eH : CoxeterHeckePresentationR2.Algebra ℚ M param ≃ₐ[ℚ]
      (TypeA ℚ 5 q ⊗[ℚ] TypeA ℚ 5 q)) :
    K ⊗[ℚ] (TypeA ℚ 5 q ⊗[ℚ] TypeA ℚ 5 q) ≃ₐ[K]
      Representation.IntertwiningMap rho rho :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans
    (HeckeRationalActionRecognitionR18.rationalEquiv K M param rho Psi)

theorem tensor_image (q : ℚ)
    (eH : CoxeterHeckePresentationR2.Algebra ℚ M param ≃ₐ[ℚ]
      (TypeA ℚ 5 q ⊗[ℚ] TypeA ℚ 5 q))
    (x : TypeA ℚ 5 q ⊗[ℚ] TypeA ℚ 5 q) :
    SourceHeckeCornerR2.image rho (tensorRealization K M param rho Psi q eH) x =
      Psi (HeckeScalarExtensionR18.coefficientMap ℚ K M param (eH.symm x)) := by
  unfold SourceHeckeCornerR2.image tensorRealization
  rw [AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  change Psi (HeckeScalarExtensionR18.scalarExtension ℚ K M param
    (1 ⊗ₜ[ℚ] eH.symm x)) = _
  rw [HeckeScalarExtensionR18.scalarExtension_tmul, one_smul]

variable (U : (Module.End K V)ˣ)
  (hU : ∀ x : CoxeterHeckePresentationR2.Algebra K M
      (fun i => algebraMap ℚ K (param i)),
    U.val.comp ((Psi x).toLinearMap.comp U.inv) =
      (Psi (HeckeDiagramAutomorphismR18.automorphism K M
        (fun i => algebraMap ℚ K (param i)) tau hM
        (fun i => congrArg (algebraMap ℚ K) (hp i)) x)).toLinearMap)
  (ell : (Fin 4 ⊕ Fin 4) ≃ ι)
  (hleft : ∀ i j : Fin 4,
    M (ell (Sum.inl i)) (ell (Sum.inl j)) = CoxeterMatrix.A 4 i j)
  (hright : ∀ i j : Fin 4,
    M (ell (Sum.inr i)) (ell (Sum.inr j)) = CoxeterMatrix.A 4 i j)
  (hcross : ∀ i j : Fin 4, M (ell (Sum.inl i)) (ell (Sum.inr j)) = 2)
  (hodd : ∀ i j, ¬Even (M i j) → param i = param j)
  (htau : ∀ i : Fin 4, tau (ell (Sum.inr i)) = ell (Sum.inl i))
  (htauLeft : ∀ i : Fin 4, tau (ell (Sum.inl i)) = ell (Sum.inr i.rev))
  (q : ℚ) (hq : q ≠ 0) (hanchor : param (ell (Sum.inl 0)) = q)

include hU htauLeft in
theorem tensor_action (a b : TypeA ℚ 5 q) :
    let eH := decomposition M param ell hleft hright hcross hodd tau htau hp q hanchor
    let alphaT := tensorRealization K M param rho Psi q eH
    U.val.comp ((SourceHeckeCornerR2.image rho alphaT (a ⊗ₜ[ℚ] b)).toLinearMap.comp U.inv) =
      (SourceHeckeCornerR2.image rho alphaT
        (b ⊗ₜ[ℚ] ((TypeA4LongestWordUnitR13.deltaUnit q hq).val * a *
          (TypeA4LongestWordUnitR13.deltaUnit q hq).inv))).toLinearMap := by
  dsimp only
  rw [tensor_image, tensor_image, hU, coefficientMap_diagram K M param tau hM hp]
  have h := HeckeA4PairActionR19.action_on_pure_tensor M param ell
    hleft hright hcross hodd tau htau htauLeft hM hp q hanchor a b
  rw [HeckeA4OppositionUnitR19.opposition_eq_deltaUnit_conjugate q hq] at h
  exact congrArg (fun x => (Psi
    (HeckeScalarExtensionR18.coefficientMap ℚ K M param x)).toLinearMap) h

end Feit.HeckeA4PairRationalActionR19
