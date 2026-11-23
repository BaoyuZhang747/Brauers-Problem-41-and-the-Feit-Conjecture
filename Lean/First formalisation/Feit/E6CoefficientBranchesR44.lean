import Feit.E6TensorComponentJointR44

/-! The original E6 component construction over its literal coefficient fields.
The generic scalar and scalar-square hypotheses are discharged by the actual
partition exponent computation: all nonspecial partitions use Q, while (3,2,1)
uses Q(sqrt(q)). This does not assert minimality of the character field or
identify the abstract tensor component with a manuscript constituent. -/
noncomputable section
open scoped TensorProduct
namespace Feit.E6CoefficientBranchesR44
open Representation HeckeBlockCorrectionR14 E6SplitGraphFieldRangeR43
open PartitionJordanStringsR3 E6JucysMurphyScalarR43 E6PartitionNormalizationR43
open E6A5ComponentGenerationR44 E6FullTwistNormalizationR43
open E6InvolutionPartitionExponentsR43

section Rational
variable (q : ℕ) (hq : 0 < q)
variable {G V A W Tab : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
  [Ring A] [Algebra ℚ A] [AddCommGroup W] [Module ℚ W]
  (rho : Representation ℚ G V) (alpha : A ≃ₐ[ℚ] IntertwiningMap rho rho)
  (mu : PartitionOf 6) (hmu : mu ≠ diagramEquiv 5) (p : ℚ)
  (E : CoxeterHeckePresentationR2.TypeA ℚ 6 (q : ℚ) ⊗[ℚ]
    CoxeterHeckePresentationR2.TypeA ℚ 2 p →ₐ[ℚ] A) (hE : Function.Surjective E)
  (r : ℚ) (hA1 : E (1 ⊗ₜ[ℚ]
    CoxeterHeckePresentationR2.generator ℚ (CoxeterMatrix.A 1) (fun _ => p) 0) = r • (1 : A))
  (sigma : A →ₐ[ℚ] Module.End ℚ W) (hsigma : Function.Injective sigma)
  (b : Module.Basis Tab ℚ W) (labels : Tab → (Fin 6 ≃ Cells mu))
  (hseminormal : ∀ t k, (1 + ((q : ℚ) - 1) • sigma (a5Map (q : ℚ) p E (E6ConcreteFullTwistR43.additive (q : ℚ) k))) (b t) =
    (q : ℚ) ^ cellContent mu (labels t k) • b t)
  (gamma phi : MulAut G) (f : ℕ) [NeZero f]
  (hgamma : gamma ^ 2 = 1) (hphi : phi ^ f = 1) (hgp : Commute gamma phi)
  (Gamma Phi : (Module.End ℚ V)ˣ)
  (hGammaGenerators : ∀ i : Fin 5,
    Gamma.val * actionMap rho alpha.toAlgHom (a5Map (q : ℚ) p E (TypeA5FullTwistProductR43.simple (q : ℚ) i)) * Gamma.inv =
      actionMap rho alpha.toAlgHom (a5Map (q : ℚ) p E (TypeA5FullTwistProductR43.simple (q : ℚ) i.rev)))
  (hPhiGenerators : ∀ i : Fin 5,
    Phi.val * actionMap rho alpha.toAlgHom (a5Map (q : ℚ) p E (TypeA5FullTwistProductR43.simple (q : ℚ) i)) * Phi.inv =
      actionMap rho alpha.toAlgHom (a5Map (q : ℚ) p E (TypeA5FullTwistProductR43.simple (q : ℚ) i)))
  (hGamma : Gamma ^ 2 = 1) (hPhi : Phi ^ f = 1) (hGP : Commute Gamma Phi)
  (hcovGamma : ∀ g, Gamma.val * rho g * Gamma.inv = rho (gamma g))
  (hcovPhi : ∀ g, Phi.val * rho g * Phi.inv = rho (phi g))

def rationalExtension (e : A) :
    Representation ℚ (Ambient gamma phi f hgamma hphi hgp) (LinearMap.range (alpha e).toLinearMap) :=
  E6TensorComponentJointR44.extension rho alpha mu (q : ℚ) p (by exact_mod_cast (Nat.ne_of_gt hq)) E hE r hA1 sigma hsigma b labels hseminormal (rationalScalar q (naturalExponent mu / 2)) (rationalScalar_ne_zero q (naturalExponent mu / 2) hq) (rational_partition_scalar q mu hmu)
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e

theorem rationalExtension_inl (e : A) (g : G) :
    rationalExtension q hq rho alpha mu hmu p E hE r hA1 sigma hsigma b labels hseminormal
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e (SemidirectProduct.inl g) = (alpha e).range.toRepresentation g := by
  apply E6TensorComponentJointR44.extension_inl

theorem rationalExtension_graph (e : A) (x : LinearMap.range (alpha e).toLinearMap) :
    (rationalExtension q hq rho alpha mu hmu p E hE r hA1 sigma hsigma b labels hseminormal
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e
      (SemidirectProduct.inr (Multiplicative.ofAdd 1, 1)) x : V) =
        (rationalScalar q (naturalExponent mu / 2)) • (actingUnit rho alpha.toAlgHom
          (E6TensorComponentJointR44.longest mu (q : ℚ) p
            (by exact_mod_cast (Nat.ne_of_gt hq)) E sigma hsigma b labels hseminormal
            (rationalScalar q (naturalExponent mu / 2)) (rationalScalar_ne_zero q (naturalExponent mu / 2) hq) (rational_partition_scalar q mu hmu))).inv (Gamma.val (x : V)) := by
  apply E6TensorComponentJointR44.extension_graph

theorem rationalExtension_field (e : A) (x : LinearMap.range (alpha e).toLinearMap) :
    (rationalExtension q hq rho alpha mu hmu p E hE r hA1 sigma hsigma b labels hseminormal
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e
      (SemidirectProduct.inr (1, Multiplicative.ofAdd 1)) x : V) = Phi.val (x : V) := by
  apply E6TensorComponentJointR44.extension_field

variable [Finite G] [NeZero (Nat.card G : ℚ)]

theorem rationalExtension_irreducible (e : A) (he : PrimitiveIdempotentR2.IsPrimitive e) :
    Representation.IsIrreducible (rationalExtension q hq rho alpha mu hmu p E hE r hA1 sigma hsigma b labels hseminormal
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e) := by
  apply E6TensorComponentJointR44.primitive_extension_irreducible
  exact he

end Rational

section Quadratic
variable (q : ℕ) (hq : 0 < q)
variable {G V A W Tab : Type*} [Group G] [AddCommGroup V] [Module (quadraticField q) V]
  [Ring A] [Algebra (quadraticField q) A] [AddCommGroup W] [Module (quadraticField q) W]
  (rho : Representation (quadraticField q) G V) (alpha : A ≃ₐ[(quadraticField q)] IntertwiningMap rho rho)
  (p : (quadraticField q))
  (E : CoxeterHeckePresentationR2.TypeA (quadraticField q) 6 (q : (quadraticField q)) ⊗[(quadraticField q)]
    CoxeterHeckePresentationR2.TypeA (quadraticField q) 2 p →ₐ[(quadraticField q)] A) (hE : Function.Surjective E)
  (r : (quadraticField q)) (hA1 : E (1 ⊗ₜ[(quadraticField q)]
    CoxeterHeckePresentationR2.generator (quadraticField q) (CoxeterMatrix.A 1) (fun _ => p) 0) = r • (1 : A))
  (sigma : A →ₐ[(quadraticField q)] Module.End (quadraticField q) W) (hsigma : Function.Injective sigma)
  (b : Module.Basis Tab (quadraticField q) W) (labels : Tab → (Fin 6 ≃ Cells (diagramEquiv 5)))
  (hseminormal : ∀ t k, (1 + ((q : (quadraticField q)) - 1) • sigma (a5Map (q : (quadraticField q)) p E (E6ConcreteFullTwistR43.additive (q : (quadraticField q)) k))) (b t) =
    (q : (quadraticField q)) ^ cellContent (diagramEquiv 5) (labels t k) • b t)
  (gamma phi : MulAut G) (f : ℕ) [NeZero f]
  (hgamma : gamma ^ 2 = 1) (hphi : phi ^ f = 1) (hgp : Commute gamma phi)
  (Gamma Phi : (Module.End (quadraticField q) V)ˣ)
  (hGammaGenerators : ∀ i : Fin 5,
    Gamma.val * actionMap rho alpha.toAlgHom (a5Map (q : (quadraticField q)) p E (TypeA5FullTwistProductR43.simple (q : (quadraticField q)) i)) * Gamma.inv =
      actionMap rho alpha.toAlgHom (a5Map (q : (quadraticField q)) p E (TypeA5FullTwistProductR43.simple (q : (quadraticField q)) i.rev)))
  (hPhiGenerators : ∀ i : Fin 5,
    Phi.val * actionMap rho alpha.toAlgHom (a5Map (q : (quadraticField q)) p E (TypeA5FullTwistProductR43.simple (q : (quadraticField q)) i)) * Phi.inv =
      actionMap rho alpha.toAlgHom (a5Map (q : (quadraticField q)) p E (TypeA5FullTwistProductR43.simple (q : (quadraticField q)) i)))
  (hGamma : Gamma ^ 2 = 1) (hPhi : Phi ^ f = 1) (hGP : Commute Gamma Phi)
  (hcovGamma : ∀ g, Gamma.val * rho g * Gamma.inv = rho (gamma g))
  (hcovPhi : ∀ g, Phi.val * rho g * Phi.inv = rho (phi g))

def quadraticExtension (e : A) :
    Representation (quadraticField q) (Ambient gamma phi f hgamma hphi hgp) (LinearMap.range (alpha e).toLinearMap) :=
  E6TensorComponentJointR44.extension rho alpha (diagramEquiv 5) (q : (quadraticField q)) p (by exact_mod_cast (Nat.ne_of_gt hq)) E hE r hA1 sigma hsigma b labels hseminormal (quadraticScalar q 7) (quadraticScalar_ne_zero q 7 hq) (quadratic_special_scalar q)
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e

theorem quadraticExtension_inl (e : A) (g : G) :
    quadraticExtension q hq rho alpha p E hE r hA1 sigma hsigma b labels hseminormal
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e (SemidirectProduct.inl g) = (alpha e).range.toRepresentation g := by
  apply E6TensorComponentJointR44.extension_inl

theorem quadraticExtension_graph (e : A) (x : LinearMap.range (alpha e).toLinearMap) :
    (quadraticExtension q hq rho alpha p E hE r hA1 sigma hsigma b labels hseminormal
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e
      (SemidirectProduct.inr (Multiplicative.ofAdd 1, 1)) x : V) =
        (quadraticScalar q 7) • (actingUnit rho alpha.toAlgHom
          (E6TensorComponentJointR44.longest (diagramEquiv 5) (q : (quadraticField q)) p
            (by exact_mod_cast (Nat.ne_of_gt hq)) E sigma hsigma b labels hseminormal
            (quadraticScalar q 7) (quadraticScalar_ne_zero q 7 hq) (quadratic_special_scalar q))).inv (Gamma.val (x : V)) := by
  apply E6TensorComponentJointR44.extension_graph

theorem quadraticExtension_field (e : A) (x : LinearMap.range (alpha e).toLinearMap) :
    (quadraticExtension q hq rho alpha p E hE r hA1 sigma hsigma b labels hseminormal
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e
      (SemidirectProduct.inr (1, Multiplicative.ofAdd 1)) x : V) = Phi.val (x : V) := by
  apply E6TensorComponentJointR44.extension_field

variable [Finite G] [NeZero (Nat.card G : (quadraticField q))]

theorem quadraticExtension_irreducible (e : A) (he : PrimitiveIdempotentR2.IsPrimitive e) :
    Representation.IsIrreducible (quadraticExtension q hq rho alpha p E hE r hA1 sigma hsigma b labels hseminormal
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e) := by
  apply E6TensorComponentJointR44.primitive_extension_irreducible
  exact he

end Quadratic

end Feit.E6CoefficientBranchesR44
