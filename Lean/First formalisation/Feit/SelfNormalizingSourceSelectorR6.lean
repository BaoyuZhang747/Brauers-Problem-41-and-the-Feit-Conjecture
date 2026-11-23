import Feit.SelfNormalizingSelectorR6

/-! The original self-normalizing subgroup and its original character are
retained in the actual full-stabilizer selector. The multiplicity, field
inclusion and automorphism supplement remain visible hypotheses for the
marked parabolic consumer to discharge. -/

noncomputable section
namespace Feit.SelfNormalizingSourceSelectorR6
open SelectorStabilizerGeometryR2 SourceSelectorCoverR2 SelfNormalizingSelectorR6

variable {N V : Type} [Group N] [Finite N] [Group.IsPerfect N]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (chi : Irr N) (R : Representation ℂ N V) [Representation.IsIrreducible R]
  (hchi : ∀ n, R.character n=chi n) (U : Subgroup N) (eta : Irr U)

theorem source_selector
    (hnorm : Subgroup.normalizer (U : Set N)=U)
    (hmult : characterInnerProduct (eta : U → ℂ) (R.character ∘ U.subtype)=1)
    (hproduct : SelectorAutomorphismGeometryR2.InnerProduct
      (automorphisms chi) (lowerAutomorphisms chi U eta))
    (hproper : U<⊤) (hfield : chi.field≤eta.field)
    (hOmega : BrauerRealisationInput (Cover chi R hchi))
    (hLower : BrauerRealisationInput (lower chi R hchi U eta)) :
    ∃ P : CyclotomicMatchedPairRealization N chi.realization (automorphisms chi),
      ∃ e : U ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
        (∀ u, P.normalEquiv ⟨(e u).val,(e u).property.1⟩=u.val) ∧
        (∀ u, P.pair.alpha.character (e u)=eta u) := by
  have hproper' : originalLower U eta<⊤ := by
    rw [originalLower_eq U eta hnorm]
    exact hproper
  have hfield' : chi.field≤(beta R U eta hmult).field := by
    rw [beta_field_eq U eta hnorm R hmult]
    exact hfield
  obtain ⟨_,P,e,he,hbeta⟩ := SourceSelectorCoverR2.source_selector chi R hchi U eta
    hmult hproduct hproper' hfield' hOmega hLower
  refine ⟨P,(originalEquiv U eta hnorm).symm.trans e,?_,?_⟩
  · intro u
    exact he ((originalEquiv U eta hnorm).symm u)
  · intro u
    change P.pair.alpha.character (e ((originalEquiv U eta hnorm).symm u))=eta u
    rw [hbeta,beta_original U eta hnorm R hmult,MulEquiv.apply_symm_apply]

end Feit.SelfNormalizingSourceSelectorR6
