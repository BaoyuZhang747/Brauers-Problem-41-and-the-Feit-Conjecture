import Feit.CharacterTwistRestrictionR3

/-! The original split-prime cuspidality transfer, using the fixed-vector
criterion already used by CarterSplitRootCarrierR14.Cuspidal. The SAME
central quotient maps corresponding proper-parabolic unipotent radicals
onto each other. The central linear factor is trivial on those radicals.
We reuse the existing exact scalar-twist restriction theorem; no ordinary
induction, coset decomposition or central-isotypy theory is reconstructed.
The index family must be the original corresponding proper parabolics.
Actual radical correspondence and the unipotent character pullback/model
identification remain precise published inputs, not a cuspidality outcome.
In Step 1 take epsilon=1 and lambda to be the actual Jordan unipotent
representation of C^F: this does not depend on the later conclusion C=M.
The nontrivial epsilon form also applies after centrality has been derived.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8OriginalCuspidalTransferR49

variable {G A K V : Type*} [Group G] [Group A] [Field K]
  [AddCommGroup V] [Module K V]

/-- SAME fixed vectors under a scalar twist and actual central pullback.
Only the map of the original radical and triviality of the linear factor
are used; surjectivity of the whole fixed-point quotient is not assumed. -/
theorem original_radical_fixed_iff
    (pi : G →* A) (U : Subgroup G) (Ua : Subgroup A)
    (hU : U.map pi = Ua) (epsilon : G →* Kˣ)
    (hepsilon : ∀ u : U, epsilon (u : G) = 1)
    (rho : Representation K A V) (v : V) :
    (∀ u : U, WreathTensor.scalarTwist epsilon (rho.comp pi) (u : G) v = v) ↔
      (∀ u : Ua, rho (u : A) v = v) := by
  have hrestriction :
      (WreathTensor.scalarTwist epsilon (rho.comp pi)).comp U.subtype =
        (rho.comp pi).comp U.subtype :=
    CharacterTwistRestrictionR3.representation_comp epsilon U.subtype hepsilon
      (MonoidHom.id Kˣ) (rho.comp pi)
  have hop (u : U) :
      WreathTensor.scalarTwist epsilon (rho.comp pi) (u : G) v =
        rho (pi (u : G)) v :=
    congrArg (fun R : Representation K U V => R u v) hrestriction
  constructor
  · intro hv u
    have hu : (u : A) ∈ U.map pi := by rw [hU]; exact u.property
    obtain ⟨g, hg, hgu⟩ := hu
    rw [← hgu]
    exact (hop ⟨g, hg⟩).symm.trans (hv ⟨g, hg⟩)
  · intro hv u
    have hu : pi (u : G) ∈ Ua := by
      rw [← hU]
      exact ⟨u, u.property, rfl⟩
    exact (hop u).trans (hv ⟨pi (u : G), hu⟩)

/-- Cuspidality in the SAME exhaustive proper-radical family is equivalent
for the literal pullback/twist model and its original adjoint model. -/
theorem original_radical_cuspidal_iff {I : Type*}
    (pi : G →* A) (U : I → Subgroup G) (Ua : I → Subgroup A)
    (hU : ∀ i, (U i).map pi = Ua i) (epsilon : G →* Kˣ)
    (hepsilon : ∀ i, ∀ u : U i, epsilon (u : G) = 1)
    (rho : Representation K A V) :
    (∀ i v, (∀ u : U i,
      WreathTensor.scalarTwist epsilon (rho.comp pi) (u : G) v = v) → v = 0) ↔
    (∀ i v, (∀ u : Ua i, rho (u : A) v = v) → v = 0) := by
  constructor
  · intro hc i v hv
    exact hc i v ((original_radical_fixed_iff pi (U i) (Ua i) (hU i)
      epsilon (hepsilon i) rho v).mpr hv)
  · intro hc i v hv
    exact hc i v ((original_radical_fixed_iff pi (U i) (Ua i) (hU i)
      epsilon (hepsilon i) rho v).mp hv)

/-- Apply the original cuspidal coefficient realization to its SAME
central-twist unipotent pullback model. This derives cuspidality downstairs;
no desired cuspidality-transfer assertion is an input. -/
theorem original_cuspidality_to_adjoint {I W : Type*}
    [AddCommGroup W] [Module K W]
    (pi : G →* A) (U : I → Subgroup G) (Ua : I → Subgroup A)
    (hU : ∀ i, (U i).map pi = Ua i) (epsilon : G →* Kˣ)
    (hepsilon : ∀ i, ∀ u : U i, epsilon (u : G) = 1)
    (rho : Representation K A V) (lambda : Representation K G W)
    (E : Representation.Equiv lambda (WreathTensor.scalarTwist epsilon (rho.comp pi)))
    (hcusp : ∀ i v, (∀ u : U i, lambda (u : G) v = v) → v = 0) :
    ∀ i v, (∀ u : Ua i, rho (u : A) v = v) → v = 0 := by
  intro i v hv
  have hfixed := (original_radical_fixed_iff pi (U i) (Ua i) (hU i)
    epsilon (hepsilon i) rho v).mpr hv
  have hz : E.symm v = 0 := by
    apply hcusp i
    intro u
    have h := LinearMap.congr_fun (E.symm.toIntertwiningMap.isIntertwining' (u : G)) v
    change E.symm (WreathTensor.scalarTwist epsilon (rho.comp pi) (u : G) v) =
      lambda (u : G) (E.symm v) at h
    rw [hfixed u] at h
    exact h.symm
  apply E.symm.injective
  simpa only [Representation.Equiv.toLinearEquiv_apply,
    Representation.Equiv.coe_toIntertwiningMap, map_zero] using hz

#check original_radical_fixed_iff
#check original_radical_cuspidal_iff
#check original_cuspidality_to_adjoint
end Feit.E8OriginalCuspidalTransferR49
