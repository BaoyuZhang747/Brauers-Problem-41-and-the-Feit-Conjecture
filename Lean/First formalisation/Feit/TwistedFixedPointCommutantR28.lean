import Feit.TwistedHarishChandraCommutantR28

/-! Explicit actual fixed-point wrapper for the accepted generic support
argument. No local notation is used in section-variable declarations; the
final declaration is elaborated synchronously and checked by its exact name. -/
noncomputable section
namespace Feit.TwistedFixedPointCommutantR28
open Representation
open TwistedHarishChandraCommutantR28
open CoinducedAutomorphismTransportR13 (subgroupEquiv)

set_option Elab.async false in
theorem fixed_point_commutes
    {W Q A V I BIdx : Type*} [Group A] [AddCommGroup V] [Module ℂ V]
    (D : CosetMinimumSource W Q)
    (F sigma gamma : A →* A) (f : ℕ)
    (hF : ∀ x, F x = gamma (sigma^[f] x))
    (hcomm : Function.Commute F sigma) (hbij : Function.Bijective sigma)
    (lift : W → A) (hprime : ∀ w, sigma (lift w) = lift w)
    (hgraph : ∀ w, gamma (lift w) = lift (D.graphW w))
    [Fintype (SkewFixedPoints.fixedSubgroup F)]
    (P : Subgroup (SkewFixedPoints.fixedSubgroup F))
    (rho : Representation ℂ P V)
    (relativeCoset : I → Q) (hfixed : ∀ i, D.graphQ (relativeCoset i) = relativeCoset i)
    (H : SupportPresentation (BIdx := BIdx) P rho
      (fun i : I => representative D F sigma gamma f hF lift hprime hgraph
        (relativeCoset i) (hfixed i)))
    (hP : P.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = P)
    (T : V ≃ₗ[ℂ] V)
    (hT : ∀ (p : P) (v : V), T (rho p v) =
      rho (subgroupEquiv (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)
        P P hP p) (T v))
    (a : IntertwiningMap (Representation.coind P.subtype rho) (Representation.coind P.subtype rho)) :
    Commute (CoinducedAutomorphismSupportR24.transportUnit
      (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) P hP rho T hT).val
      a.toLinearMap := by
  apply LinearMap.ext
  intro x
  exact commutes P rho
    (fun i : I => representative D F sigma gamma f hF lift hprime hgraph
      (relativeCoset i) (hfixed i)) H
    (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) hP T hT
    (fun i => representative_fixed D F sigma gamma f hF lift hprime hgraph
      hcomm hbij (relativeCoset i) (hfixed i)) a x

#check Feit.TwistedFixedPointCommutantR28.fixed_point_commutes

end Feit.TwistedFixedPointCommutantR28
