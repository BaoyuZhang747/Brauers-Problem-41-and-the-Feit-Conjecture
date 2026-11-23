import Feit.E6A5ComponentGenerationR44

/-! Original split E6 tensor-component connection. The selected A1 scalar
branch and original A5*A1 presentation supply the A5 map; its surjectivity is
proved and fed into the saved same-range graph/field construction. No desired
A5-surjectivity, inner action, scalar-square or extension is an input. -/
noncomputable section
open scoped TensorProduct
namespace Feit.E6TensorComponentJointR44
open Representation HeckeBlockCorrectionR14 E6SplitGraphFieldRangeR43
open PartitionJordanStringsR3 E6JucysMurphyScalarR43 E6PartitionNormalizationR43
open E6A5ComponentGenerationR44

variable {K G V A W Tab : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Ring A] [Algebra K A] [AddCommGroup W] [Module K W]
  (rho : Representation K G V) (alpha : A ≃ₐ[K] IntertwiningMap rho rho)
  (mu : PartitionOf 6) (q p : K) (hq : q ≠ 0)
  (E : CoxeterHeckePresentationR2.TypeA K 6 q ⊗[K]
    CoxeterHeckePresentationR2.TypeA K 2 p →ₐ[K] A) (hE : Function.Surjective E)
  (r : K) (hA1 : E (1 ⊗ₜ[K]
    CoxeterHeckePresentationR2.generator K (CoxeterMatrix.A 1) (fun _ => p) 0) = r • (1 : A))
  (sigma : A →ₐ[K] Module.End K W) (hsigma : Function.Injective sigma)
  (b : Module.Basis Tab K W) (labels : Tab → (Fin 6 ≃ Cells mu))
  (hseminormal : ∀ t k, (1 + (q - 1) • sigma (a5Map q p E (E6ConcreteFullTwistR43.additive q k))) (b t) =
    q ^ cellContent mu (labels t k) • b t)
  (c : K) (hc : c ≠ 0) (hcq : c ^ 2 = q ^ naturalExponent mu)
  (gamma phi : MulAut G) (f : ℕ) [NeZero f]
  (hgamma : gamma ^ 2 = 1) (hphi : phi ^ f = 1) (hgp : Commute gamma phi)
  (Gamma Phi : (Module.End K V)ˣ)
  (hGammaGenerators : ∀ i : Fin 5,
    Gamma.val * actionMap rho alpha.toAlgHom (a5Map q p E (TypeA5FullTwistProductR43.simple q i)) * Gamma.inv =
      actionMap rho alpha.toAlgHom (a5Map q p E (TypeA5FullTwistProductR43.simple q i.rev)))
  (hPhiGenerators : ∀ i : Fin 5,
    Phi.val * actionMap rho alpha.toAlgHom (a5Map q p E (TypeA5FullTwistProductR43.simple q i)) * Phi.inv =
      actionMap rho alpha.toAlgHom (a5Map q p E (TypeA5FullTwistProductR43.simple q i)))
  (hGamma : Gamma ^ 2 = 1) (hPhi : Phi ^ f = 1) (hGP : Commute Gamma Phi)
  (hcovGamma : ∀ g, Gamma.val * rho g * Gamma.inv = rho (gamma g))
  (hcovPhi : ∀ g, Phi.val * rho g * Phi.inv = rho (phi g))

abbrev longest : Aˣ :=
  E6OriginalHeckeJointR43.longest mu q hq (a5Map q p E) sigma hsigma b labels hseminormal c hc hcq

def extension (e : A) :
    Representation K (Ambient gamma phi f hgamma hphi hgp) (LinearMap.range (alpha e).toLinearMap) :=
  E6OriginalHeckeJointR43.extension rho alpha mu q hq (a5Map q p E)
    (a5Map_surjective q p E hE r hA1) sigma hsigma b labels hseminormal c hc hcq
    gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
    hGamma hPhi hGP hcovGamma hcovPhi e

theorem extension_inl (e : A) (g : G) :
    extension rho alpha mu q p hq E hE r hA1 sigma hsigma b labels hseminormal c hc hcq
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e (SemidirectProduct.inl g) =
        (alpha e).range.toRepresentation g := by
  apply E6OriginalHeckeJointR43.extension_inl

theorem extension_graph (e : A) (x : LinearMap.range (alpha e).toLinearMap) :
    (extension rho alpha mu q p hq E hE r hA1 sigma hsigma b labels hseminormal c hc hcq
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e
      (SemidirectProduct.inr (Multiplicative.ofAdd 1, 1)) x : V) =
        c • (actingUnit rho alpha.toAlgHom
          (longest mu q p hq E sigma hsigma b labels hseminormal c hc hcq)).inv (Gamma.val (x : V)) := by
  apply E6OriginalHeckeJointR43.extension_graph

theorem extension_field (e : A) (x : LinearMap.range (alpha e).toLinearMap) :
    (extension rho alpha mu q p hq E hE r hA1 sigma hsigma b labels hseminormal c hc hcq
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e
      (SemidirectProduct.inr (1, Multiplicative.ofAdd 1)) x : V) = Phi.val (x : V) := by
  apply E6OriginalHeckeJointR43.extension_field

variable [Finite G] [NeZero (Nat.card G : K)]

theorem primitive_extension_irreducible (e : A) (he : PrimitiveIdempotentR2.IsPrimitive e) :
    Representation.IsIrreducible
      (extension rho alpha mu q p hq E hE r hA1 sigma hsigma b labels hseminormal c hc hcq
        gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
        hGamma hPhi hGP hcovGamma hcovPhi e) := by
  apply E6OriginalHeckeIrreducibleR43.primitive_extension_irreducible
  exact he

end Feit.E6TensorComponentJointR44
