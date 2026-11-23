import Feit.E6InvolutionHeckeFixedRangesR43
import Feit.E6SplitCorrectedGraphFieldR43

/-! Split E6 Step 2: the actual Hecke generator lines discharge field fixation
inside the joint graph-field extension. Full-commutant fixation, a stable
replacement primitive and a desired extension are not inputs. -/
noncomputable section
namespace Feit.E6HeckeJointExtensionR43
open Representation HeckeBlockCorrectionR14 E6SplitGraphFieldRangeR43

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
  (Gamma Phi : (Module.End K V)ˣ) (B : Aˣ)
  (hinner : ∀ a : A,
    Gamma.val * actionMap rho alpha.toAlgHom a * Gamma.inv =
      (actingUnit rho alpha.toAlgHom B).val * actionMap rho alpha.toAlgHom a *
        (actingUnit rho alpha.toAlgHom B).inv)
  (hGamma : Gamma ^ 2 = 1) (hB : B ^ 2 = 1) (hPhi : Phi ^ f = 1)
  (hGP : Commute Gamma Phi)
  (hconj : ∀ a : A,
    (alpha (fieldAction a)).toLinearMap = Phi.val * (alpha a).toLinearMap * Phi.inv)
  (hcovGamma : ∀ g, Gamma.val * rho g * Gamma.inv = rho (gamma g))
  (hcovPhi : ∀ g, Phi.val * rho g * Phi.inv = rho (phi g))

/-- The joint extension is constructed from supported Hecke lines, with the
same original field operator and graph correction. -/
def extension (e : A) :
    Representation K (Ambient gamma phi f hgamma hphi hgp) (LinearMap.range (alpha e).toLinearMap) :=
  E6SplitCorrectedGraphFieldR43.extension rho alpha gamma phi f hgamma hphi hgp
    Gamma Phi B hinner hGamma hB hPhi hGP
    (E6InvolutionHeckeFixedRangesR43.commutes rho alpha M q H hH fieldAction
      hind hq hq1 hline Phi hconj)
    hcovGamma hcovPhi (alpha e)

theorem extension_inl (e : A) (g : G) :
    extension rho alpha M q H hH fieldAction hind hq hq1 hline gamma phi f hgamma hphi hgp
      Gamma Phi B hinner hGamma hB hPhi hGP hconj hcovGamma hcovPhi e
      (SemidirectProduct.inl g) = (alpha e).range.toRepresentation g :=
  E6SplitCorrectedGraphFieldR43.extension_inl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (alpha e) g

theorem extension_graph (e : A) (x : LinearMap.range (alpha e).toLinearMap) :
    (extension rho alpha M q H hH fieldAction hind hq hq1 hline gamma phi f hgamma hphi hgp
      Gamma Phi B hinner hGamma hB hPhi hGP hconj hcovGamma hcovPhi e
      (SemidirectProduct.inr (Multiplicative.ofAdd 1, 1)) x : V) =
        Gamma.val ((actingUnit rho alpha.toAlgHom B).inv (x : V)) :=
  E6SplitCorrectedGraphFieldR43.extension_graph _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (alpha e) x

theorem extension_field (e : A) (x : LinearMap.range (alpha e).toLinearMap) :
    (extension rho alpha M q H hH fieldAction hind hq hq1 hline gamma phi f hgamma hphi hgp
      Gamma Phi B hinner hGamma hB hPhi hGP hconj hcovGamma hcovPhi e
      (SemidirectProduct.inr (1, Multiplicative.ofAdd 1)) x : V) = Phi.val (x : V) :=
  E6SplitCorrectedGraphFieldR43.extension_field _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (alpha e) x

end Feit.E6HeckeJointExtensionR43