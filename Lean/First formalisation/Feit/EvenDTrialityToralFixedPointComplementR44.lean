import Feit.EvenDTrialityToralOuterComplementR44
import Feit.HomogeneousSkewOriginalPointCovarianceR8

/-! Restrict the original corrected scheme maps to the SAME finite group
through its actual injective point embedding. Their periods and commutation
are deduced from scheme identities and point covariance, then the exact
independent outer coordinates give the true generated complement.

The finite maps sigma/gamma are the original restrictions; no copy of S,
faithful-image replacement, inverse Frobenius or assumed complement is
introduced. The point model and published outer-coordinate dictionary must
still be instantiated on the original D4 group. -/

noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDTrialityToralFixedPointComplementR44
open AlgebraicSchemeActionR8 EvenDTrialityToralOuterComplementR44

variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  {S : Type} [Group S]
  (e : S →* (base k ⟶ G.X)) (he : Function.Injective e)
  (sigma gamma : MulAut S) (psi delta F : End G)
  (hpsi : ∀ n, e n ≫ psi.hom.hom=e (sigma n))
  (hdelta : ∀ n, e n ≫ delta.hom.hom=e (gamma n))
  (hfixed : ∀ n, e n ≫ F.hom.hom=e n)

include he hpsi hdelta hfixed in
theorem original_finite_relations (r : ℕ)
    (hpower : psi^r=F) (hcube : delta^3=1) (hcomm : Commute psi delta) :
    sigma^r=1 ∧ gamma^3=1 ∧ Commute sigma gamma := by
  have hs : sigma^r=1 := by
    ext n
    apply he
    have hp := HomogeneousSkewOriginalPointCovarianceR8.power_point
      k G psi e (MonoidHom.id (MulAut S)) sigma hpsi n r
    rw [hpower,hfixed] at hp
    exact hp.symm
  have hg : gamma^3=1 := by
    ext n
    apply he
    have hp := HomogeneousSkewOriginalPointCovarianceR8.power_point
      k G delta e (MonoidHom.id (MulAut S)) gamma hdelta n 3
    rw [hcube] at hp
    change e n ≫ 𝟙 G.X=e ((gamma^3) n) at hp
    rw [Category.comp_id] at hp
    exact hp.symm
  have hc : Commute sigma gamma := by
    apply MulEquiv.ext
    intro n
    apply he
    have hh := congrArg (fun f : End G => e n ≫ f.hom.hom) hcomm.eq
    change e n ≫ (delta.hom.hom ≫ psi.hom.hom)=
      e n ≫ (psi.hom.hom ≫ delta.hom.hom) at hh
    rw [← Category.assoc,hdelta,hpsi,← Category.assoc,hpsi,hdelta] at hh
    exact hh
  exact ⟨hs,hg,hc⟩

include he hpsi hdelta hfixed in
/-- This supplies the literal houter clause for the original generated
actor in ToralRawMatched, using scheme-derived finite periods. -/
theorem original_true_complement
    (r : ℕ) (hpower : psi^r=F) (hcube : delta^3=1) (hcomm : Commute psi delta)
    {Q R : Type} [Group Q] [Group R]
    (field : MulAut S →* Q) (graph : MulAut S →* R)
    (hfg : field gamma=1) (hgs : graph sigma=1)
    (hfo : orderOf (field sigma)=r) (hgo : orderOf (graph gamma)=3)
    (hfield_inner : ∀ s, field (MulAut.conj s)=1)
    (hgraph_inner : ∀ s, graph (MulAut.conj s)=1)
    (z : generated sigma gamma)
    (hz : (z : MulAut S) ∈ (MulAut.conj : S →* MulAut S).range) : z=1 := by
  obtain ⟨hs,hg,hc⟩ := original_finite_relations
    k G e he sigma gamma psi delta F hpsi hdelta hfixed r hpower hcube hcomm
  exact generated_inner_intersection (MulAut.conj : S →* MulAut S)
    sigma gamma hc r hs hg field graph hfg hgs hfo hgo hfield_inner hgraph_inner z hz

end Feit.EvenDTrialityToralFixedPointComplementR44
