import Feit.B3ConnectedOriginalHeckeSplitR50
import Feit.B3ConnectedOriginalHeckeFieldR50
import Feit.B3ConnectedOriginalPrincipalModelR50
import Feit.RationalMatrixBaseChangeR2
import Feit.HeckeScalarExtensionR18

/-! The original B1 x B2 principal constituent has a rational upper.
The positive rational Hecke splitting, its coefficient extension, and the
same coinduced-model comparison construct all matrix algebra and action
identifications internally. The original complex HL identification and the
three literal normalized averages remain precise source data. Their field
stability derives full commutant commutation, covariance and period.
Only occurrence of the same original irreducible is supplied; no selected
trace, rational matrix splitting, basis, or extension is an input. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.B3ConnectedOriginalHeckeUpperR50
open Representation StandardMatrixProductCornerR2
open B3LinearOriginalInducedResponseR48 B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalFieldOperatorsR49 B3ConnectedOriginalPrincipalModelR50
open B3ConnectedOriginalHeckeDescentR50 CoxeterHeckePresentationR2
open HeckeCoxeterBasisInputR2 HeckeAbsoluteSimpleInputR2
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open RadicalAverageTranslationR14 (theta)

variable {G : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ) = (c : ℂ))
  (K : IntermediateField ℚ ℂ)

local instance subgroupFintype : Fintype B := Fintype.ofFinite B
local instance fieldAdd : AddCommGroup (fieldSpace B beta hbeta K) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance fieldModule : Module K (fieldSpace B beta hbeta K) :=
  Submodule.module (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance originalAdd : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))

variable (M : CoxeterMatrix (Fin 1 ⊕ Fin 2)) (q : ℚ)
  (hleft : ∀ i j : Fin 1, M (Sum.inl i) (Sum.inl j) = sourceBMatrix 1 i j)
  (hright : ∀ i j : Fin 2, M (Sum.inr i) (Sum.inr j) = sourceBMatrix 2 i j)
  (hcross : ∀ (i : Fin 1) (j : Fin 2), M (Sum.inl i) (Sum.inr j) = 2)
  (TK : (Fin 1 ⊕ Fin 2) → IntertwiningMap
    (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
  (Phi : CoxeterHeckePresentationR2.Algebra ℂ M
      (fun _ => algebraMap K ℂ (algebraMap ℚ K q)) ≃ₐ[ℂ]
    IntertwiningMap (original B beta) (original B beta))
  (U : (Fin 1 ⊕ Fin 2) → Subgroup G)
  (representative : (Fin 1 ⊕ Fin 2) → G) (scale : (Fin 1 ⊕ Fin 2) → K)
  (hKoperator : ∀ i (f : fieldSpace B beta hbeta K),
    (TK i f).val = scale i • theta (K := K) (U i) (representative i) f.val)
  (hCoperator : ∀ i (f : Space B beta),
    (Phi (generator ℂ M (fun _ => algebraMap K ℂ (algebraMap ℚ K q)) i) f).val =
      algebraMap K ℂ (scale i) • theta (K := ℂ) (U i) (representative i) f.val)
  (phi : MulAut G) (hB : B.map phi.toMonoidHom = B)
  (hline : ∀ b : B, beta (subgroupEquiv phi B B hB b) = beta b)
  (hU : ∀ i, (U i).map phi.toMonoidHom = U i)
  (hfixed : ∀ i, phi (representative i) = representative i)

include hleft hright hcross hKoperator hCoperator hB hline hU hfixed in
theorem original_principal_rational_upper
    (hBasis : TypeBBasisInput.{0}) (hAbsolute : TypeBAbsoluteSimpleInput.{0,0})
    (hq : 0 < q) (hK : K = ⊥)
    (chi : OrdinaryIrreducibleCharacter G)
    (f : IntertwiningMap chi.representation (original B beta)) (hf : f ≠ 0) :
    ∃ X : OrdinaryIrreducibleCharacter (CyclicAutomorphismAmbient.Ambient phi),
      X.field = ⊥ ∧ ∀ g, X.character (SemidirectProduct.inl g) = chi.character g := by
  classical
  obtain ⟨m1, m2, d1, d2, hd1, hd2, ⟨eQ⟩⟩ :=
    B3ConnectedOriginalHeckeSplitR50.original_positive_split M q hleft hright hcross
      hBasis hAbsolute hq
  let n : Fin m1 × Fin m2 → Type := fun ij => Fin (d1 ij.1) × Fin (d2 ij.2)
  letI : ∀ i, NeZero (d1 i) := hd1
  letI : ∀ i, NeZero (d2 i) := hd2
  let j0 : ∀ ij, n ij := fun _ => (0, 0)
  let Psi := originalHeckeEquiv B beta hbeta K M (fun _ => algebraMap ℚ K q)
    TK Phi U representative scale hKoperator hCoperator
  let alpha : MatrixProduct (K := K) n ≃ₐ[K]
      IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K) :=
    (RationalMatrixBaseChangeR2.splitBaseChange K n eQ).symm.trans
      ((HeckeScalarExtensionR18.scalarExtension ℚ K M (fun _ => q)).trans Psi)
  exact B3ConnectedOriginalPrincipalR50.original_principal_rational_upper K n
    (fieldInduction B beta hbeta K) (original B beta) alpha
    (originalComplexAlgebra B beta hbeta K n alpha)
    (originalComparison B beta hbeta K)
    (original_complex_action B beta hbeta K n alpha) hK j0 phi
    (fieldUnit B beta hbeta K phi hB hline)
    (B3ConnectedOriginalHeckeFieldR50.original_full_commutant B beta hbeta K phi hB hline
      M (fun _ => algebraMap ℚ K q) Psi TK
      (originalHeckeEquiv_generator B beta hbeta K M (fun _ => algebraMap ℚ K q)
        TK Phi U representative scale hKoperator hCoperator)
      U representative scale hU hfixed hKoperator)
    (field_conjugation B beta hbeta K phi hB hline)
    (field_period B beta hbeta K phi hB hline) chi f hf

set_option pp.maxSteps 20000 in
#check Feit.B3ConnectedOriginalHeckeUpperR50.original_principal_rational_upper
end Feit.B3ConnectedOriginalHeckeUpperR50
