import Feit.E6SplitGraphFieldRangeR43

/-!
Apply the joint range extension to the prescribed graph correction in split
E6. The actual Hecke component, inner-action identity and field-fixedness are
inputs; the corrected graph period, covariance, graph-field commutation and
joint extension on the SAME primitive range are constructed here.
-/
noncomputable section
namespace Feit.E6SplitCorrectedGraphFieldR43
open Representation HeckeBlockCorrectionR14 E6SplitGraphFieldRangeR43

variable {K G V A : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Ring A] [Algebra K A] (rho : Representation K G V)
  (alpha : A ≃ₐ[K] IntertwiningMap rho rho)
  (gamma phi : MulAut G) (f : ℕ) [NeZero f]
  (hgamma : gamma ^ 2 = 1) (hphi : phi ^ f = 1) (hgp : Commute gamma phi)
  (Gamma Phi : (Module.End K V)ˣ) (B : Aˣ)
  (hinner : ∀ a : A,
    Gamma.val * actionMap rho alpha.toAlgHom a * Gamma.inv =
      (actingUnit rho alpha.toAlgHom B).val * actionMap rho alpha.toAlgHom a *
        (actingUnit rho alpha.toAlgHom B).inv)
  (hGamma : Gamma ^ 2 = 1) (hB : B ^ 2 = 1) (hPhi : Phi ^ f = 1)
  (hGP : Commute Gamma Phi)
  (hfixed : ∀ a : IntertwiningMap rho rho, Commute Phi.val a.toLinearMap)
  (hcovGamma : ∀ g, Gamma.val * rho g * Gamma.inv = rho (gamma g))
  (hcovPhi : ∀ g, Phi.val * rho g * Phi.inv = rho (phi g))

include hinner in
/-- The same corrected graph operator centralises the FULL actual commutant. -/
theorem corrected_full_commutes (a : IntertwiningMap rho rho) :
    Commute (corrected rho alpha.toAlgHom Gamma B).val a.toLinearMap := by
  obtain ⟨b, rfl⟩ := alpha.surjective a
  exact HeckeBlockCorrectionR14.corrected_commutes rho alpha.toAlgHom Gamma B hinner b

/-- The two prescribed generators give one joint representation on the
literal range of e. An extension or stable replacement range is not supplied. -/
def extension (e : IntertwiningMap rho rho) :
    Representation K (Ambient gamma phi f hgamma hphi hgp) (LinearMap.range e.toLinearMap) :=
  onRange rho gamma phi f hgamma hphi hgp
    (corrected rho alpha.toAlgHom Gamma B) Phi
    (corrected_pow rho alpha.toAlgHom Gamma B hinner 2 hGamma hB) hPhi
    (corrected_graph_commutes_field rho alpha.toAlgHom Gamma Phi B hGP (hfixed (alpha B.val)))
    (corrected_covariance rho alpha.toAlgHom Gamma B gamma.toMonoidHom hcovGamma)
    hcovPhi
    (corrected_full_commutes rho alpha Gamma B hinner)
    hfixed e

theorem extension_inl (e : IntertwiningMap rho rho) (g : G) :
    extension rho alpha gamma phi f hgamma hphi hgp Gamma Phi B hinner hGamma hB hPhi hGP
      hfixed hcovGamma hcovPhi e (SemidirectProduct.inl g) = e.range.toRepresentation g :=
  onRange_inl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e g

theorem extension_graph (e : IntertwiningMap rho rho) (x : LinearMap.range e.toLinearMap) :
    (extension rho alpha gamma phi f hgamma hphi hgp Gamma Phi B hinner hGamma hB hPhi hGP
      hfixed hcovGamma hcovPhi e (SemidirectProduct.inr (Multiplicative.ofAdd 1, 1)) x : V) =
      Gamma.val ((actingUnit rho alpha.toAlgHom B).inv (x : V)) := by
  exact onRange_graph _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e x

theorem extension_field (e : IntertwiningMap rho rho) (x : LinearMap.range e.toLinearMap) :
    (extension rho alpha gamma phi f hgamma hphi hgp Gamma Phi B hinner hGamma hB hPhi hGP
      hfixed hcovGamma hcovPhi e (SemidirectProduct.inr (1, Multiplicative.ofAdd 1)) x : V) =
      Phi.val (x : V) :=
  onRange_field _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e x

end Feit.E6SplitCorrectedGraphFieldR43