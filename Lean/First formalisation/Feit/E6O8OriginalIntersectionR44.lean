import Feit.E6O8DualNormalizerR44
import Feit.RegularSemilinearExtensionR8

/-! The actual lower intersection in O8 comes from the same rational
dual-normalizer argument, not an assumed subgroup equality. The regular
Levi may contain diagonal elements outside the original normal group;
the lower group is precisely its intersection with that normal group.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E6O8OriginalIntersectionR44
open RegularSemilinearExtensionR8 E6O8DualNormalizerR44

variable {N0 V E D S Q Qstar : Type} [Group N0] [Group V] [Group E]
  [Group D] [Group S] [Group Q] [Group Qstar]
  (j : N0 →* V) (rho : E →* MulAut V)
  (P : Subgroup (V ⋊[rho] E)) (L : Subgroup V)

theorem original_intersection
    (hLP : ∀ l ∈ L, (SemidirectProduct.inl l : V ⋊[rho] E) ∈ P)
    (q : normalPair rho P j.range →* Q)
    (hq : q.ker = L.comap (normalPair rho P j.range).subtype)
    (i : D →* S) (Lstar : Subgroup D) (s : S)
    (qstar : D →* Qstar) (hqstar : qstar.ker = Lstar)
    (dual : Q →* Qstar) (hfaithful : Function.Injective dual)
    (hcentral : (Subgroup.centralizer ({s} : Set S)).comap i ≤ Lstar)
    (htransport : ∀ n : normalPair rho P j.range, ∃ d : D,
      dual (q n) = qstar d ∧
        ∃ l : Lstar, i d * s * (i d)⁻¹ = i l.val * s * (i l.val)⁻¹) :
    (special j rho).range ⊓ P = (j.range ⊓ L).map SemidirectProduct.inl := by
  have hNP := normal_pair_le rho P j.range L q hq i Lstar s qstar hqstar
    dual hfaithful hcentral htransport
  ext x
  constructor
  · rintro ⟨⟨n, rfl⟩, hp⟩
    refine ⟨j n, ⟨⟨n, rfl⟩, ?_⟩, rfl⟩
    exact hNP (j n) ⟨n, rfl⟩ hp
  · rintro ⟨v, ⟨⟨n, hn⟩, hl⟩, rfl⟩
    refine ⟨⟨n, ?_⟩, hLP v hl⟩
    change SemidirectProduct.inl (j n) = SemidirectProduct.inl v
    exact congrArg SemidirectProduct.inl hn

end Feit.E6O8OriginalIntersectionR44
