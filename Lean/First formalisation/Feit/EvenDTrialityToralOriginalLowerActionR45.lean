import Feit.SubgroupActionRestrictionR8
import Feit.EvenDTrialityToralParameterLineR45

/-! The original O14 lower action is constructed on the actual T <= S.
The original upper B-action is retained, including its kernel. Its field
and graph generators have the actual pinned point formulas on T. The
finite positive-field restriction is proved bijective using its injective
point map; it is not made an automorphism of a group scheme.

The two original generators therefore preserve T in both directions.
The retained subgroup restriction theorem constructs the whole B-action,
with literal inclusion and corrected-field/graph formulas. This discharges
an independently supplied lower action and its generator/covariance clauses
in ParameterLine and RawMatched. The actual torus, point inclusion, pinned
root formulas and positive-field restriction are still original source
bindings; no global action of finite B on the infinite algebraic torus is
assumed. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDTrialityToralOriginalLowerActionR45
open SubgroupActionRestrictionR8
open EvenDTrialityToralParameterLineR45

variable {S B E P : Type} [Group S] [Group B] [Group E]
  (T : Subgroup S) [Finite T]
  (a : B →* MulAut S) (sigma gamma : B)
  (hgenerate : Subgroup.zpowers sigma ⊔ Subgroup.zpowers gamma=⊤)
  (w : E) (rootT : torusOperators w →* MulAut T)
  (v0 g0 : torusOperators w)
  (e : S → P) (he : Function.Injective e)
  (rootPoint : torusOperators w → P → P)
  (hroot : ∀ g t, e ((rootT g t : T) : S)=rootPoint g (e (t : S)))
  (F : P → P) (hF : Function.Injective F)
  (fieldT : T →* T) (hfield : ∀ t, e ((fieldT t : T) : S)=F (e (t : S)))
  (hsigma : ∀ t : T, e (a sigma (t : S))=rootPoint (v0⁻¹) (F (e (t : S))))
  (hgamma : ∀ t : T, e (a gamma (t : S))=rootPoint (g0⁻¹) (e (t : S)))

include he hF hfield in
private theorem field_injective : Function.Injective fieldT := by
  intro x y h
  apply Subtype.ext
  apply he
  apply hF
  rw [← hfield, ← hfield, h]

include hgenerate he hroot hF hfield hsigma hgamma in
/-- Same original upper action, same literal subgroup, and exact generator
formulas. No lower action or its full-actor covariance is a premise. -/
theorem exists_original_lower_action :
    ∃ b : B →* MulAut T,
      (∀ z t, (b z t : S)=a z (t : S)) ∧
      (∀ t, b sigma t=rootT (v0⁻¹) (fieldT t)) ∧
      (∀ t, b gamma t=rootT (g0⁻¹) t) := by
  let f : MulAut T := MulEquiv.ofBijective fieldT
    ((Finite.injective_iff_bijective).mp (field_injective T e he F hF fieldT hfield))
  let s : MulAut T := rootT (v0⁻¹) * f
  let g : MulAut T := rootT (g0⁻¹)
  have hs (t : T) : (s t : S)=a sigma (t : S) := by
    apply he
    change e ((rootT (v0⁻¹) (fieldT t) : T) : S)=e (a sigma (t : S))
    rw [hroot,hfield,hsigma]
  have hg (t : T) : (g t : S)=a gamma (t : S) := by
    apply he
    change e ((rootT (g0⁻¹) t : T) : S)=e (a gamma (t : S))
    rw [hroot,hgamma]
  have htop : (⊤ : Subgroup B) ≤ preserves a T := by
    rw [← hgenerate]
    exact sup_le
      (Subgroup.zpowers_le.mpr (mem_of_square a T sigma s hs))
      (Subgroup.zpowers_le.mpr (mem_of_square a T gamma g hg))
  let b : B →* MulAut T :=
    (lowerHom a T ⊤ htop).comp (Subgroup.topEquiv.symm.toMonoidHom)
  have hb (z : B) (t : T) : (b z t : S)=a z (t : S) := rfl
  refine ⟨b,hb,?_,?_⟩
  · intro t
    apply Subtype.ext
    exact (hb sigma t).trans (hs t).symm
  · intro t
    apply Subtype.ext
    exact (hb gamma t).trans (hg t).symm

end Feit.EvenDTrialityToralOriginalLowerActionR45
