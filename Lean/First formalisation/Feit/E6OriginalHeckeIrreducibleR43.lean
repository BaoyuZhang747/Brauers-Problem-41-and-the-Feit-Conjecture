import Feit.E6OriginalHeckeJointR43
import Feit.WreathTensorIrreducibility

/-! Irreducibility of the actual same-range split extension follows from its
literal primitive normal restriction. This reuses the existing primitive-range
and restriction irreducibility theorems; no new semisimple theory is developed. -/
noncomputable section
namespace Feit.E6OriginalHeckeIrreducibleR43
open Representation HeckeBlockCorrectionR14 E6SplitGraphFieldRangeR43
open PartitionJordanStringsR3 E6JucysMurphyScalarR43 E6PartitionNormalizationR43
open E6OriginalHeckeJointR43

variable {K G V A W Tab : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Ring A] [Algebra K A] [AddCommGroup W] [Module K W]
  (rho : Representation K G V) (alpha : A ≃ₐ[K] IntertwiningMap rho rho)
  (mu : PartitionOf 6) (q : K) (hq : q ≠ 0)
  (H : CoxeterHeckePresentationR2.TypeA K 6 q →ₐ[K] A) (hH : Function.Surjective H)
  (sigma : A →ₐ[K] Module.End K W) (hsigma : Function.Injective sigma)
  (b : Module.Basis Tab K W) (labels : Tab → (Fin 6 ≃ Cells mu))
  (hseminormal : ∀ t k, (1 + (q - 1) • sigma (H (E6ConcreteFullTwistR43.additive q k))) (b t) =
    q ^ cellContent mu (labels t k) • b t)
  (c : K) (hc : c ≠ 0) (hcq : c ^ 2 = q ^ naturalExponent mu)
  (gamma phi : MulAut G) (f : ℕ) [NeZero f]
  (hgamma : gamma ^ 2 = 1) (hphi : phi ^ f = 1) (hgp : Commute gamma phi)
  (Gamma Phi : (Module.End K V)ˣ)
  (hGammaGenerators : ∀ i : Fin 5,
    Gamma.val * actionMap rho alpha.toAlgHom (H (TypeA5FullTwistProductR43.simple q i)) * Gamma.inv =
      actionMap rho alpha.toAlgHom (H (TypeA5FullTwistProductR43.simple q i.rev)))
  (hPhiGenerators : ∀ i : Fin 5,
    Phi.val * actionMap rho alpha.toAlgHom (H (TypeA5FullTwistProductR43.simple q i)) * Phi.inv =
      actionMap rho alpha.toAlgHom (H (TypeA5FullTwistProductR43.simple q i)))
  (hGamma : Gamma ^ 2 = 1) (hPhi : Phi ^ f = 1) (hGP : Commute Gamma Phi)
  (hcovGamma : ∀ g, Gamma.val * rho g * Gamma.inv = rho (gamma g))
  (hcovPhi : ∀ g, Phi.val * rho g * Phi.inv = rho (phi g))


variable [Finite G] [NeZero (Nat.card G : K)]

/-- The original joint extension on the chosen primitive range is irreducible
under the usual Maschke condition on its normal subgroup. -/
theorem primitive_extension_irreducible (e : A) (he : PrimitiveIdempotentR2.IsPrimitive e) :
    Representation.IsIrreducible
      (extension rho alpha mu q hq H hH sigma hsigma b labels hseminormal c hc hcq
        gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
        hGamma hPhi hGP hcovGamma hcovPhi e) := by
  let R := extension rho alpha mu q hq H hH sigma hsigma b labels hseminormal c hc hcq
    gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
    hGamma hPhi hGP hcovGamma hcovPhi e
  have hi : Representation.IsIrreducible (alpha e).range.toRepresentation :=
    SimplePrimitiveRangeEquivalenceR18.range_irreducible_of_ringEquiv rho alpha.toRingEquiv e he
  have hr : R.comp SemidirectProduct.inl = (alpha e).range.toRepresentation := by
    apply MonoidHom.ext
    intro g
    exact extension_inl rho alpha mu q hq H hH sigma hsigma b labels hseminormal c hc hcq
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e g
  letI : Representation.IsIrreducible (R.comp SemidirectProduct.inl) := hr.symm ▸ hi
  exact WreathTensor.irreducible_of_comp R SemidirectProduct.inl

end Feit.E6OriginalHeckeIrreducibleR43
