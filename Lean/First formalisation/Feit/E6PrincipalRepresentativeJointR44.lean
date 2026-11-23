import Feit.E6PrincipalSpaceJointR44
import Feit.E6OriginalGraphSupportR44
import Feit.E6CarterAmbientIndependenceR44

/-! E6 Step 2 on the SAME original principal space, now deriving the graph
support from the actual representative equalities and the inducing character.
Support and independence both follow from the SAME full Carter basis and its
distinct generator/identity indices. Carter basis/model, original relative
root/parameter and representative dictionary, splitting and seminormal
constituent allocation remain precise inputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E6PrincipalRepresentativeJointR44
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open HeckeBlockCorrectionR14 E6SplitGraphFieldRangeR43
open StandardMatrixProductCornerR2 MatrixComponentRangeR14 E6SameBlockOperatorsR44
open PartitionJordanStringsR3 E6JucysMurphyScalarR43 E6PartitionNormalizationR43
open E6A5ComponentGenerationR44 E6OriginalBlockDictionaryR44
open scoped TensorProduct

variable {K G I J W Tab : Type*} [Field K] [Group G]
  (B : Subgroup G) [Fintype B]
  (gamma eta : MulAut G) (gammaB etaB : MulAut B)
  (hGB : ∀ b : B, gamma (b : G) = (gammaB b : G))
  (hEB : ∀ b : B, eta (b : G) = (etaB b : G))
  (theta : B →* Kˣ) (hThetaG : ∀ b, theta (gammaB b) = theta b)
  (hThetaE : ∀ b, theta (etaB b) = theta b)


variable (carter : Module.Basis J K (IntertwiningMap (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K))))) (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K)))))))
  (representative : J → G) (scale : J → K)
  (hfixed : ∀ w, eta (representative w) = representative w)
  (hoperator : ∀ w, (carter w).toLinearMap = scale w •
    sandwichOperator (weightedAverage B ((fun b : B => (theta b : K)))) (MonoidAlgebra.single (representative w) (1 : K)))
  [Fintype I] [DecidableEq I] (n : I → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [AddCommGroup W] [Module K W]
  (phi : MatrixProduct (K := K) n ≃ₐ[K] IntertwiningMap (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K))))) (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K)))))) (i : I)
  (mu : PartitionOf 6) (q p : K) (hq : q ≠ 0) (hq1 : q ≠ 1) (hp : p ≠ 0) (hp1 : p ≠ 1)
  (E : CoxeterHeckePresentationR2.TypeA K 6 q ⊗[K]
    CoxeterHeckePresentationR2.TypeA K 2 p →ₐ[K] MatrixProduct (K := K) n)
  (hE : Function.Surjective E)


variable
  (identityIndex : J) (hidentity : (carter identityIndex).toLinearMap = 1)
  (leftIndex : Fin 5 → J) (hneL : ∀ j, leftIndex j ≠ identityIndex)
  (normL : Fin 5 → Kˣ) (hscaleL : ∀ j, scale (leftIndex j) = (normL j : K))
  (bL1 bL2 : Fin 5 → B)
  (hrepL : ∀ j, gamma (representative (leftIndex j)) =
    (bL1 j : G) * representative (leftIndex j.rev) * (bL2 j : G))
  (hgeneratorL : ∀ j, ((actionMap (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K))))) phi.toAlgHom).comp (left E)) (TypeA5FullTwistProductR43.simple q j) =
    (carter (leftIndex j)).toLinearMap)
  (rightIndex : J) (hneR : rightIndex ≠ identityIndex)
  (normR : Kˣ) (hscaleR : scale rightIndex = (normR : K)) (bR1 bR2 : B)
  (hrepR : gamma (representative rightIndex) =
    (bR1 : G) * representative rightIndex * (bR2 : G))
  (hgeneratorR : ((actionMap (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K))))) phi.toAlgHom).comp (right E)) (CoxeterHeckePresentationR2.generator K (CoxeterMatrix.A 1) (fun _ => p) 0) = (carter rightIndex).toLinearMap)
  (sigma : Matrix (n i) (n i) K →ₐ[K] Module.End K W) (hsigma : Function.Injective sigma)
  (b : Module.Basis Tab K W) (labels : Tab → (Fin 6 ≃ Cells mu))
  (hseminormal : ∀ t k,
    (1 + (q - 1) • sigma (a5Map q p (componentMap n i q p E)
      (E6ConcreteFullTwistR43.additive q k))) (b t) =
        q ^ cellContent mu (labels t k) • b t)
  (c : K) (hc : c ≠ 0) (hcq : c ^ 2 = q ^ naturalExponent mu)
  (f : ℕ) [NeZero f] (hgamma : gamma ^ 2 = 1) (heta : eta ^ f = 1)
  (hge : Commute gamma eta)

def extension (e : Matrix (n i) (n i) K) :
    Representation K (Ambient gamma eta f hgamma heta hge)
      (LinearMap.range (blockAction n (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K))))) phi i e).toLinearMap) :=
  E6PrincipalSpaceJointR44.extension B gamma eta gammaB etaB hGB hEB ((fun b : B => (theta b : K))) ((fun b : B => congrArg (fun u : Kˣ => (u : K)) (hThetaG b))) ((fun b : B => congrArg (fun u : Kˣ => (u : K)) (hThetaE b)))
    carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
    (by
      intro j
      exact E6CarterAmbientIndependenceR44.full_basis_two_cell (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K))))) carter
        (leftIndex j) identityIndex (hneL j) 1 (((actionMap (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K))))) phi.toAlgHom).comp (left E)) (TypeA5FullTwistProductR43.simple q j))
        (by simpa only [Units.val_one, one_smul] using hgeneratorL j) hidentity)
    (E6CarterAmbientIndependenceR44.full_basis_two_cell (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K))))) carter
      rightIndex identityIndex hneR 1 (((actionMap (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K))))) phi.toAlgHom).comp (right E)) (CoxeterHeckePresentationR2.generator K (CoxeterMatrix.A 1) (fun _ => p) 0))
      (by simpa only [Units.val_one, one_smul] using hgeneratorR) hidentity)
    (by
      intro j
      rw [hgeneratorL j, hgeneratorL j.rev, hoperator (leftIndex j),
        hoperator (leftIndex j.rev), hscaleL j, hscaleL j.rev]
      exact E6OriginalGraphSupportR44.exists_supported_scalar B theta gamma gammaB hGB hThetaG
        (representative (leftIndex j)) (representative (leftIndex j.rev))
        (bL1 j) (bL2 j) (hrepL j) (normL j) (normL j.rev))
    (by
      rw [hgeneratorR, hoperator rightIndex, hscaleR]
      exact E6OriginalGraphSupportR44.exists_supported_scalar B theta gamma gammaB hGB hThetaG
        (representative rightIndex) (representative rightIndex) bR1 bR2 hrepR normR normR)
    sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge e

theorem extension_inl (e : Matrix (n i) (n i) K) (g : G) :
    extension B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge e
      (SemidirectProduct.inl g) = (blockAction n (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K))))) phi i e).range.toRepresentation g := by
  apply E6PrincipalSpaceJointR44.extension_inl

theorem extension_field_original (e : Matrix (n i) (n i) K)
    (x : LinearMap.range (blockAction n (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K))))) phi i e).toLinearMap) :
    (extension B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge e
      (SemidirectProduct.inr (1, Multiplicative.ofAdd 1)) x).val.val.val =
        MonoidAlgebra.domCongr K K eta x.val.val.val := by
  apply E6PrincipalSpaceJointR44.extension_field_original

/-- The literal nested range inherits its pointwise additive group. -/
local instance standardRangeAddCommGroup (j : n i) :
    AddCommGroup (LinearMap.range (blockAction n
      (originalRepresentation (weightedAverage B (fun b : B => (theta b : K)))) phi i (diagonalUnit j)).toLinearMap) := by
  letI : AddCommGroup (PrincipalSpace (K := K) (weightedAverage B (fun b : B => (theta b : K)))) :=
    Submodule.addCommGroup (R := K) (M := MonoidAlgebra K G) _
  letI : AddCommGroup (blockSpace n (originalRepresentation (weightedAverage B (fun b : B => (theta b : K)))) phi i) :=
    Submodule.addCommGroup (R := K)
      (M := PrincipalSpace (K := K) (weightedAverage B (fun b : B => (theta b : K)))) _
  exact Submodule.addCommGroup (R := K)
    (M := blockSpace n (originalRepresentation (weightedAverage B (fun b : B => (theta b : K)))) phi i) _

variable [CharZero K] [Finite G]

theorem standard_extension_absolutely_irreducible (j : n i)
    (L : Type*) [Field L] [Algebra K L] :
    Representation.IsIrreducible (IntegralReduction.baseChange (O := K) (k := L)
      (G := Ambient gamma eta f hgamma heta hge)
      (M := LinearMap.range (blockAction n
        (originalRepresentation (weightedAverage B (fun b : B => (theta b : K))))
        phi i (diagonalUnit j)).toLinearMap)
      (extension B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
        carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
        identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
        rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
        sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge (diagonalUnit j))) := by
  apply E6PrincipalSpaceJointR44.standard_extension_absolutely_irreducible

end Feit.E6PrincipalRepresentativeJointR44
