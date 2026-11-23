import Feit.E6OriginalBlockDictionaryR44
import Feit.E6SplitMatrixJointR44

/-! Joint extension on a constituent range inside the ORIGINAL isotypic block.
The full tensor presentation, ambient graph action and full field commutation
derive the local component map and both restricted operators. Their periods,
commutation and covariance descend from the same ambient operators. Absolute
irreducibility follows for the SAME chosen standard matrix idempotent.
Original ambient presentation/splitting, seminormal constituent allocation and
geometric generator actions remain explicit. No all-22 character claim. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace Feit.E6OriginalAmbientJointR44
open Representation HeckeBlockCorrectionR14 E6SplitGraphFieldRangeR43
open StandardMatrixProductCornerR2 MatrixComponentRangeR14 E6SameBlockOperatorsR44
open PartitionJordanStringsR3 E6JucysMurphyScalarR43 E6PartitionNormalizationR43
open E6A5ComponentGenerationR44 E6OriginalBlockDictionaryR44

variable {K G V I W Tab : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Fintype I] [DecidableEq I] (n : I → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [AddCommGroup W] [Module K W]
  (rho : Representation K G V)
  (phi : MatrixProduct (K := K) n ≃ₐ[K] IntertwiningMap rho rho) (i : I)
  (mu : PartitionOf 6) (q p : K) (hq : q ≠ 0)
  (E : CoxeterHeckePresentationR2.TypeA K 6 q ⊗[K]
    CoxeterHeckePresentationR2.TypeA K 2 p →ₐ[K] MatrixProduct (K := K) n)
  (hE : Function.Surjective E)
  (sigma : Matrix (n i) (n i) K →ₐ[K] Module.End K W) (hsigma : Function.Injective sigma)
  (b : Module.Basis Tab K W) (labels : Tab → (Fin 6 ≃ Cells mu))
  (hseminormal : ∀ t k,
    (1 + (q - 1) • sigma (a5Map q p (componentMap n i q p E)
      (E6ConcreteFullTwistR43.additive q k))) (b t) =
        q ^ cellContent mu (labels t k) • b t)
  (c : K) (hc : c ≠ 0) (hcq : c ^ 2 = q ^ naturalExponent mu)
  (gamma eta : MulAut G) (f : ℕ) [NeZero f]
  (hgamma : gamma ^ 2 = 1) (heta : eta ^ f = 1) (hge : Commute gamma eta)
  (Gamma Phi : (Module.End K V)ˣ)
  (hleft : ∀ j : Fin 5,
    Gamma.val * actionMap rho phi.toAlgHom (left E (TypeA5FullTwistProductR43.simple q j)) * Gamma.inv =
      actionMap rho phi.toAlgHom (left E (TypeA5FullTwistProductR43.simple q j.rev)))
  (hright : Gamma.val * actionMap rho phi.toAlgHom (right E
      (CoxeterHeckePresentationR2.generator K (CoxeterMatrix.A 1) (fun _ => p) 0)) * Gamma.inv =
    actionMap rho phi.toAlgHom (right E
      (CoxeterHeckePresentationR2.generator K (CoxeterMatrix.A 1) (fun _ => p) 0)))
  (hPhiCommute : ∀ u : IntertwiningMap rho rho, Commute Phi.val u.toLinearMap)
  (hGamma : Gamma ^ 2 = 1) (hPhi : Phi ^ f = 1) (hGP : Commute Gamma Phi)
  (hcovGamma : ∀ g, Gamma.val * rho g * Gamma.inv = rho (gamma g))
  (hcovPhi : ∀ g, Phi.val * rho g * Phi.inv = rho (eta g))

local notation "R0" => blockRepresentation n rho phi i
local notation "A0" => blockAction n rho phi i
local notation "E0" => componentMap n i q p E
local notation "HG" => gamma_block_stable n rho phi i q p E hq hE Gamma hleft hright
local notation "HP" => hPhiCommute (component n rho phi i 1)
local notation "GB" => graphOperator n rho phi i q p E hq hE Gamma hleft hright
local notation "PB" => fieldOperator n rho phi i Phi hPhiCommute

def extension (e : Matrix (n i) (n i) K) :
    Representation K (Ambient gamma eta f hgamma heta hge)
      (LinearMap.range (A0 e).toLinearMap) :=
  E6SplitMatrixJointR44.extension R0 A0 (AlgEquiv.refl : Matrix (n i) (n i) K ≃ₐ[K] Matrix (n i) (n i) K)
    mu q p hq E0 (componentMap_surjective n i q p E hE)
    sigma hsigma b labels hseminormal c hc hcq gamma eta f hgamma heta hge GB PB
    (graph_generator_action n rho phi i q p E hq hE Gamma hleft hright)
    (field_generator_action n rho phi i q p E Phi hPhiCommute)
    (blockUnit_pow n rho phi i Gamma HG 2 hGamma)
    (blockUnit_pow n rho phi i Phi HP f hPhi)
    (blockUnit_commute n rho phi i Gamma Phi HG HP hGP)
    (blockUnit_covariance n rho phi i Gamma HG gamma.toMonoidHom hcovGamma)
    (blockUnit_covariance n rho phi i Phi HP eta.toMonoidHom hcovPhi) e

theorem extension_inl (e : Matrix (n i) (n i) K) (g : G) :
    extension n rho phi i mu q p hq E hE sigma hsigma b labels hseminormal c hc hcq
      gamma eta f hgamma heta hge Gamma Phi hleft hright hPhiCommute hGamma hPhi hGP
      hcovGamma hcovPhi e (SemidirectProduct.inl g) = (A0 e).range.toRepresentation g := by
  apply E6SplitMatrixJointR44.extension_inl

/-- The field generator has the original ambient Phi value on the nested range. -/
theorem extension_field_ambient (e : Matrix (n i) (n i) K)
    (x : LinearMap.range (A0 e).toLinearMap) :
    (extension n rho phi i mu q p hq E hE sigma hsigma b labels hseminormal c hc hcq
      gamma eta f hgamma heta hge Gamma Phi hleft hright hPhiCommute hGamma hPhi hGP
      hcovGamma hcovPhi e (SemidirectProduct.inr (1, Multiplicative.ofAdd 1)) x).val.val =
        Phi.val x.val.val := by
  have h := E6SplitMatrixJointR44.extension_field R0 A0
    (AlgEquiv.refl : Matrix (n i) (n i) K ≃ₐ[K] Matrix (n i) (n i) K) mu q p hq E0
    (componentMap_surjective n i q p E hE) sigma hsigma b labels hseminormal c hc hcq
    gamma eta f hgamma heta hge GB PB
    (graph_generator_action n rho phi i q p E hq hE Gamma hleft hright)
    (field_generator_action n rho phi i q p E Phi hPhiCommute)
    (blockUnit_pow n rho phi i Gamma HG 2 hGamma)
    (blockUnit_pow n rho phi i Phi HP f hPhi)
    (blockUnit_commute n rho phi i Gamma Phi HG HP hGP)
    (blockUnit_covariance n rho phi i Gamma HG gamma.toMonoidHom hcovGamma)
    (blockUnit_covariance n rho phi i Phi HP eta.toMonoidHom hcovPhi) e x
  exact congrArg Subtype.val h

variable [CharZero K] [Finite G]

theorem standard_extension_absolutely_irreducible (j : n i)
    (L : Type*) [Field L] [Algebra K L] :
    Representation.IsIrreducible (IntegralReduction.baseChange (k := L)
      (extension n rho phi i mu q p hq E hE sigma hsigma b labels hseminormal c hc hcq
        gamma eta f hgamma heta hge Gamma Phi hleft hright hPhiCommute hGamma hPhi hGP
        hcovGamma hcovPhi (diagonalUnit j))) := by
  apply E6SplitMatrixJointR44.standard_extension_absolutely_irreducible

end Feit.E6OriginalAmbientJointR44
