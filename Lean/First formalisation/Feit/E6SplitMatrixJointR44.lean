import Feit.E6SplitMatrixAbsoluteRangeR44

/-! The original joint operators on a supplied split matrix component.
The rank-one scalar and A5-surjectivity premises are derived from that actual
component, and the selected standard matrix range is absolutely irreducible.
The original component dictionary, seminormal model and ambient generator
actions remain explicit; no all-22 constituent claim is made. -/
noncomputable section
open scoped TensorProduct
namespace Feit.E6SplitMatrixJointR44
open Representation HeckeBlockCorrectionR14 E6SplitGraphFieldRangeR43
open PartitionJordanStringsR3 E6JucysMurphyScalarR43 E6PartitionNormalizationR43
open E6A5ComponentGenerationR44

variable {K G V A W Tab n : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Ring A] [Algebra K A] [AddCommGroup W] [Module K W]
  [Fintype n] [DecidableEq n]
  (rho : Representation K G V) (alpha : A ≃ₐ[K] IntertwiningMap rho rho)
  (S : A ≃ₐ[K] Matrix n n K)
  (mu : PartitionOf 6) (q p : K) (hq : q ≠ 0)
  (E : CoxeterHeckePresentationR2.TypeA K 6 q ⊗[K]
    CoxeterHeckePresentationR2.TypeA K 2 p →ₐ[K] A) (hE : Function.Surjective E)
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
    (E6RankOneComponentBranchR44.left_surjective_of_split_component p E hE S) sigma hsigma b labels hseminormal c hc hcq
    gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
    hGamma hPhi hGP hcovGamma hcovPhi e

theorem extension_inl (e : A) (g : G) :
    extension rho alpha S mu q p hq E hE sigma hsigma b labels hseminormal c hc hcq
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e (SemidirectProduct.inl g) =
        (alpha e).range.toRepresentation g := by
  apply E6OriginalHeckeJointR43.extension_inl

theorem extension_graph (e : A) (x : LinearMap.range (alpha e).toLinearMap) :
    (extension rho alpha S mu q p hq E hE sigma hsigma b labels hseminormal c hc hcq
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e
      (SemidirectProduct.inr (Multiplicative.ofAdd 1, 1)) x : V) =
        c • (actingUnit rho alpha.toAlgHom
          (longest mu q p hq E sigma hsigma b labels hseminormal c hc hcq)).inv (Gamma.val (x : V)) := by
  apply E6OriginalHeckeJointR43.extension_graph

theorem extension_field (e : A) (x : LinearMap.range (alpha e).toLinearMap) :
    (extension rho alpha S mu q p hq E hE sigma hsigma b labels hseminormal c hc hcq
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e
      (SemidirectProduct.inr (1, Multiplicative.ofAdd 1)) x : V) = Phi.val (x : V) := by
  apply E6OriginalHeckeJointR43.extension_field

variable [CharZero K] [Finite G]

/-- After every coefficient field extension, the exact joint extension on
this same standard matrix range is irreducible. -/
theorem standard_extension_absolutely_irreducible (j : n)
    (L : Type*) [Field L] [Algebra K L] :
    Representation.IsIrreducible (IntegralReduction.baseChange (k := L)
      (extension rho alpha S mu q p hq E hE sigma hsigma b labels hseminormal c hc hcq
        gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
        hGamma hPhi hGP hcovGamma hcovPhi
        (E6SplitMatrixAbsoluteRangeR44.standardIdempotent S j))) := by
  apply E6SplitMatrixAbsoluteRangeR44.extension_absolutely_irreducible
    rho alpha S j _ SemidirectProduct.inl _ L
  apply MonoidHom.ext
  intro g
  exact extension_inl rho alpha S mu q p hq E hE sigma hsigma b labels hseminormal c hc hcq
    gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
    hGamma hPhi hGP hcovGamma hcovPhi _ g

end Feit.E6SplitMatrixJointR44
