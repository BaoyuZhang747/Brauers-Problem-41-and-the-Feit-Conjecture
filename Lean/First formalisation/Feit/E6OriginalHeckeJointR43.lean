import Feit.E6RawGraphInnerR43
import Feit.E6SplitCorrectedGraphFieldR43

/-! The split E6 same-range joint construction from actual A5-component data.
Full-twist square, the longest-word unit, its normalization and graph inner
action are derived. Exact original field/graph generator actions, actual
component identification and individual seminormal eigenvalues remain visible.
Line independence is NOT required on a selected component: it fails for the
one-dimensional constituents. Obtain coefficient-one actions in the full
ambient Hecke algebra before restricting. No whole E6 claim is made here. -/
noncomputable section
namespace Feit.E6OriginalHeckeJointR43
open Representation HeckeBlockCorrectionR14 E6SplitGraphFieldRangeR43
open PartitionJordanStringsR3 E6JucysMurphyScalarR43 E6PartitionNormalizationR43
open E6SeminormalCorrectionR43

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

/-- The original component longest word, with inverse derived from its square. -/
abbrev longest : Aˣ :=
  componentLongestUnit mu q hq H sigma hsigma b labels hseminormal c hc hcq

include hH hGammaGenerators in
theorem graph_inner (a : A) :
    Gamma.val * actionMap rho alpha.toAlgHom a * Gamma.inv =
      (actingUnit rho alpha.toAlgHom
        (longest mu q hq H sigma hsigma b labels hseminormal c hc hcq)).val *
          actionMap rho alpha.toAlgHom a *
      (actingUnit rho alpha.toAlgHom
        (longest mu q hq H sigma hsigma b labels hseminormal c hc hcq)).inv :=
  E6RawGraphInnerR43.inner_action rho alpha.toAlgHom q H
    (longest mu q hq H sigma hsigma b labels hseminormal c hc hcq) rfl
    hH Gamma hGammaGenerators a

include hH hPhiGenerators in
theorem field_component_fixed (a : A) :
    Phi.val * actionMap rho alpha.toAlgHom a * Phi.inv = actionMap rho alpha.toAlgHom a := by
  let E := (actionMap rho alpha.toAlgHom).comp H
  let F : Module.End K V →ₐ[K] Module.End K V :=
    ((LinearMap.GeneralLinearGroup.toLinearEquiv Phi).conjAlgEquiv K).toAlgHom
  have heq : F.comp E = E := by
    apply CoxeterHeckePresentationR2.hom_ext K (CoxeterMatrix.A 5) (fun _ => q)
    intro i
    exact hPhiGenerators i
  obtain ⟨x, rfl⟩ := hH a
  exact congrArg (fun f : CoxeterHeckePresentationR2.TypeA K 6 q →ₐ[K] Module.End K V => f x) heq

include hH hPhiGenerators in
theorem field_commutes (a : IntertwiningMap rho rho) : Commute Phi.val a.toLinearMap := by
  obtain ⟨x, rfl⟩ := alpha.surjective a
  have h := congrArg (fun z : Module.End K V => z * Phi.val)
    (field_component_fixed rho alpha q H hH Phi hPhiGenerators x)
  change Phi.val * actionMap rho alpha.toAlgHom x = actionMap rho alpha.toAlgHom x * Phi.val
  simpa only [mul_assoc, Phi.inv_val, mul_one] using h

include hH hGammaGenerators in
theorem corrected_inner (a : A) :
    Gamma.val * actionMap rho alpha.toAlgHom a * Gamma.inv =
      (actingUnit rho alpha.toAlgHom
        (componentCorrection mu q hq H sigma hsigma b labels hseminormal c hc hcq)).val *
          actionMap rho alpha.toAlgHom a *
      (actingUnit rho alpha.toAlgHom
        (componentCorrection mu q hq H sigma hsigma b labels hseminormal c hc hcq)).inv :=
  (graph_inner rho alpha mu q hq H hH sigma hsigma b labels hseminormal c hc hcq
    Gamma hGammaGenerators a).trans
    (E6FullTwistNormalizationR43.acting_normalized_conjugation rho alpha.toAlgHom
      (longest mu q hq H sigma hsigma b labels hseminormal c hc hcq) c hc a).symm

def extension (e : A) :
    Representation K (Ambient gamma phi f hgamma hphi hgp) (LinearMap.range (alpha e).toLinearMap) :=
  E6SplitCorrectedGraphFieldR43.extension rho alpha gamma phi f hgamma hphi hgp
    Gamma Phi (componentCorrection mu q hq H sigma hsigma b labels hseminormal c hc hcq)
    (corrected_inner rho alpha mu q hq H hH sigma hsigma b labels hseminormal c hc hcq
      Gamma hGammaGenerators)
    hGamma (componentCorrection_square mu q hq H sigma hsigma b labels hseminormal c hc hcq)
    hPhi hGP (field_commutes rho alpha q H hH Phi hPhiGenerators) hcovGamma hcovPhi (alpha e)

theorem extension_inl (e : A) (g : G) :
    extension rho alpha mu q hq H hH sigma hsigma b labels hseminormal c hc hcq
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e (SemidirectProduct.inl g) =
        (alpha e).range.toRepresentation g := by
  apply E6SplitCorrectedGraphFieldR43.extension_inl

theorem extension_graph (e : A) (x : LinearMap.range (alpha e).toLinearMap) :
    (extension rho alpha mu q hq H hH sigma hsigma b labels hseminormal c hc hcq
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e
      (SemidirectProduct.inr (Multiplicative.ofAdd 1, 1)) x : V) =
        c • (actingUnit rho alpha.toAlgHom
          (longest mu q hq H sigma hsigma b labels hseminormal c hc hcq)).inv (Gamma.val (x : V)) := by
  rw [extension, E6SplitCorrectedGraphFieldR43.extension_graph]
  exact E6FullTwistNormalizationR43.corrected_formula rho alpha.toAlgHom
    (longest mu q hq H sigma hsigma b labels hseminormal c hc hcq) c hc Gamma
    (graph_inner rho alpha mu q hq H hH sigma hsigma b labels hseminormal c hc hcq
      Gamma hGammaGenerators) (x : V)

theorem extension_field (e : A) (x : LinearMap.range (alpha e).toLinearMap) :
    (extension rho alpha mu q hq H hH sigma hsigma b labels hseminormal c hc hcq
      gamma phi f hgamma hphi hgp Gamma Phi hGammaGenerators hPhiGenerators
      hGamma hPhi hGP hcovGamma hcovPhi e
      (SemidirectProduct.inr (1, Multiplicative.ofAdd 1)) x : V) = Phi.val (x : V) := by
  apply E6SplitCorrectedGraphFieldR43.extension_field

end Feit.E6OriginalHeckeJointR43
