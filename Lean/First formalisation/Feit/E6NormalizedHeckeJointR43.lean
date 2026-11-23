import Feit.E6FullTwistNormalizationR43

/-! The normalized split E6 joint extension, with the precise manuscript graph
operator c*T^-1*Gamma on the SAME range. The full-twist scalar identity is still
an explicit original-proof obligation; supported Hecke lines, covariance and
the original periods are kept separate. -/
noncomputable section
namespace Feit.E6NormalizedHeckeJointR43
open Representation HeckeBlockCorrectionR14 E6SplitGraphFieldRangeR43
open E6FullTwistNormalizationR43

variable {K G V A I : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Ring A] [Algebra K A] (rho : Representation K G V)
  (alpha : A ≃ₐ[K] IntertwiningMap rho rho)
  (M : CoxeterMatrix I) (q : I → K)
  (H : CoxeterHeckePresentationR2.Algebra K M q →ₐ[K] A)
  (hH : Function.Surjective H) (fieldAction : A →ₐ[K] A)
  (hind : ∀ i, LinearIndependent K ![H (CoxeterHeckePresentationR2.generator K M q i), (1 : A)])
  (hq : ∀ i, q i ≠ 0) (hq1 : ∀ i, q i ≠ 1)
  (hline : ∀ i, ∃ c : K, fieldAction (H (CoxeterHeckePresentationR2.generator K M q i)) =
    c • H (CoxeterHeckePresentationR2.generator K M q i))
  (gamma phi : MulAut G) (f : ℕ) [NeZero f]
  (hgamma : gamma ^ 2 = 1) (hphi : phi ^ f = 1) (hgp : Commute gamma phi)
  (Gamma Phi : (Module.End K V)ˣ) (T : Aˣ) (c : K) (hc : c ≠ 0)
  (hinner : ∀ a : A,
    Gamma.val * actionMap rho alpha.toAlgHom a * Gamma.inv =
      (actingUnit rho alpha.toAlgHom T).val * actionMap rho alpha.toAlgHom a *
        (actingUnit rho alpha.toAlgHom T).inv)
  (hGamma : Gamma ^ 2 = 1) (hT : T.val ^ 2 = c ^ 2 • (1 : A)) (hPhi : Phi ^ f = 1)
  (hGP : Commute Gamma Phi)
  (hconj : ∀ a : A,
    (alpha (fieldAction a)).toLinearMap = Phi.val * (alpha a).toLinearMap * Phi.inv)
  (hcovGamma : ∀ g, Gamma.val * rho g * Gamma.inv = rho (gamma g))
  (hcovPhi : ∀ g, Phi.val * rho g * Phi.inv = rho (phi g))

include hinner in
/-- Scaling the longest-word unit preserves the original graph inner action. -/
theorem normalized_inner (a : A) :
    Gamma.val * actionMap rho alpha.toAlgHom a * Gamma.inv =
      (actingUnit rho alpha.toAlgHom (normalizedUnit T c hc)).val *
        actionMap rho alpha.toAlgHom a *
          (actingUnit rho alpha.toAlgHom (normalizedUnit T c hc)).inv :=
  (hinner a).trans (acting_normalized_conjugation rho alpha.toAlgHom T c hc a).symm

/-- The literal range acquires the split product-actor extension using B=T/c. -/
def extension (e : A) :
    Representation K (Ambient gamma phi f hgamma hphi hgp) (LinearMap.range (alpha e).toLinearMap) :=
  E6HeckeJointExtensionR43.extension rho alpha M q H hH fieldAction hind hq hq1 hline
    gamma phi f hgamma hphi hgp Gamma Phi (normalizedUnit T c hc)
    (normalized_inner rho alpha Gamma T c hc hinner) hGamma
    (normalized_square T c hc hT) hPhi hGP hconj hcovGamma hcovPhi e

theorem extension_inl (e : A) (g : G) :
    extension rho alpha M q H hH fieldAction hind hq hq1 hline gamma phi f hgamma hphi hgp
      Gamma Phi T c hc hinner hGamma hT hPhi hGP hconj hcovGamma hcovPhi e
      (SemidirectProduct.inl g) = (alpha e).range.toRepresentation g := by
  apply E6HeckeJointExtensionR43.extension_inl

/-- Exact manuscript formula, using the original Gamma and longest-word T. -/
theorem extension_graph (e : A) (x : LinearMap.range (alpha e).toLinearMap) :
    (extension rho alpha M q H hH fieldAction hind hq hq1 hline gamma phi f hgamma hphi hgp
      Gamma Phi T c hc hinner hGamma hT hPhi hGP hconj hcovGamma hcovPhi e
      (SemidirectProduct.inr (Multiplicative.ofAdd 1, 1)) x : V) =
        c • (actingUnit rho alpha.toAlgHom T).inv (Gamma.val (x : V)) := by
  rw [extension, E6HeckeJointExtensionR43.extension_graph]
  exact corrected_formula rho alpha.toAlgHom T c hc Gamma hinner (x : V)

theorem extension_field (e : A) (x : LinearMap.range (alpha e).toLinearMap) :
    (extension rho alpha M q H hH fieldAction hind hq hq1 hline gamma phi f hgamma hphi hgp
      Gamma Phi T c hc hinner hGamma hT hPhi hGP hconj hcovGamma hcovPhi e
      (SemidirectProduct.inr (1, Multiplicative.ofAdd 1)) x : V) = Phi.val (x : V) := by
  apply E6HeckeJointExtensionR43.extension_field

end Feit.E6NormalizedHeckeJointR43
