import Feit.OrdinarySelectorSupplementTransportR6
import Feit.OrdinarySelectorCoordinateTraceR6
import Feit.SourceSelectorMatchedPairR2

/-! Exact transport of the selected beta and the source-selector matched
cover. The existing projector-trace identity proves equality of beta fields.
The same cover, lower group and coefficient representations are reused under
the actual group isomorphism, with the original lower subgroup and beta
identified explicitly. A single Clifford conjugator gives the construction
for every original constituent. Source selection, supplement and beta-field
inclusion remain explicit upstream premises; the concrete a=1 and small-field
consumers derive these, with total eta multiplicity one still OPEN. No target
field inclusion, target supplement or new Brauer realization is assumed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinarySelectorMatchedTransportR6
open SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6
open SelectorAutomorphismGeometryR2 SourceSelectorCoverR2

local instance {N : Type} [Group N] (chi : Irr N) :
    Nonempty (Fin chi.realization.dimension) := ⟨⟨0, chi.realization.degree_pos⟩⟩
local instance {N : Type} [Group N] (chi : Irr N) :
    Representation.IsIrreducible chi.realization.representation := chi.realization.irreducible

section Fields
variable {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
  (e : A ≃* B) (U : Subgroup A) (eta0 : Irr U) (theta : Irr A) (psi : Irr B)
  (hpull : VirtualFiberProduct.pullbackIrr e psi = theta)
  (hs : characterInnerProduct (eta0 : U → ℂ)
    (theta.realization.representation.character ∘ U.subtype) = 1)

include hpull hs in
theorem multiplicity_transport :
    characterInnerProduct (eta e U eta0 : upper e U → ℂ)
      (psi.realization.representation.character ∘ (upper e U).subtype) = 1 := by
  have htheta : theta.realization.representation.character = (theta : A → ℂ) :=
    theta.realization_character
  have hpsi : psi.realization.representation.character = (psi : B → ℂ) :=
    psi.realization_character
  rw [htheta] at hs
  rw [hpsi]
  change characterInnerProduct (eta e U eta0 : upper e U → ℂ) (fun u => psi u.val) = 1
  rw [← restriction_pairing, hpull]
  exact hs

variable (ht : characterInnerProduct (eta e U eta0 : upper e U → ℂ)
  (psi.realization.representation.character ∘ (upper e U).subtype) = 1)

include hpull in
theorem beta_apply_of_pullback (m : originalLower U eta0) :
    beta theta.realization.representation U eta0 hs m =
      beta psi.realization.representation (upper e U) (eta e U eta0) ht
        (lowerEquiv e U eta0 m) := by
  subst theta
  exact OrdinarySelectorCoordinateTraceR6.beta_apply_transport e U eta0 psi ht m

include hpull in
theorem beta_field_of_pullback :
    (beta theta.realization.representation U eta0 hs).field =
      (beta psi.realization.representation (upper e U) (eta e U eta0) ht).field := by
  subst theta
  exact OrdinarySelectorCoordinateTraceR6.beta_field_transport e U eta0 psi ht

include hpull in
theorem field_inclusion_transport
    (hfield : theta.field ≤ (beta theta.realization.representation U eta0 hs).field) :
    psi.field ≤ (beta psi.realization.representation (upper e U) (eta e U eta0) ht).field := by
  have htheta : theta.field = psi.field := by
    rw [← hpull]
    exact VirtualCentralizer.pullbackIrr_field e psi
  rw [← htheta, ← beta_field_of_pullback e U eta0 theta psi hpull hs ht]
  exact hfield
end Fields

section CoverNames
variable {N : Type} [Group N] [Finite N] [Group.IsPerfect N] (chi : Irr N)

abbrev cover := SourceSelectorCoverR2.Cover chi chi.realization.representation
  (fun n => congrFun chi.realization_character n)

abbrev coverLower (U : Subgroup N) (eta0 : Irr U) :=
  SourceSelectorCoverR2.lower chi chi.realization.representation
    (fun n => congrFun chi.realization_character n) U eta0
end CoverNames

section Assembly
variable {A B : Type} [Group A] [Group B] [Finite A] [Finite B] [Group.IsPerfect A]
  (e : A ≃* B) (U : Subgroup A) (eta0 : Irr U) (theta : Irr A) (psi : Irr B)
  (hpull : VirtualFiberProduct.pullbackIrr e psi = theta)
  (hs : characterInnerProduct (eta0 : U → ℂ)
    (theta.realization.representation.character ∘ U.subtype) = 1)
  (hproduct : InnerProduct (automorphisms theta) (lowerAutomorphisms theta U eta0))
  (hproper : originalLower U eta0 < ⊤)
  (hfield : theta.field ≤ (beta theta.realization.representation U eta0 hs).field)
  (hOmega : BrauerRealisationInput (cover theta))
  (hLower : BrauerRealisationInput (coverLower theta U eta0))

include hpull hproduct hproper hfield hOmega hLower in
theorem source_selector_transport :
    ∃ ht : characterInnerProduct (eta e U eta0 : upper e U → ℂ)
        (psi.realization.representation.character ∘ (upper e U).subtype) = 1,
      (beta theta.realization.representation U eta0 hs).field =
        (beta psi.realization.representation (upper e U) (eta e U eta0) ht).field ∧
      psi.field ≤ (beta psi.realization.representation (upper e U) (eta e U eta0) ht).field ∧
      originalLower (upper e U) (eta e U eta0) < ⊤ ∧
      InnerProduct (automorphisms psi)
        (lowerAutomorphisms psi (upper e U) (eta e U eta0)) ∧
      Representation.IsIrreducible
        (betaRepresentation psi.realization.representation (upper e U) (eta e U eta0)) ∧
      ∃ P : CyclotomicMatchedPairRealization B psi.realization (automorphisms psi),
        ∃ f : originalLower (upper e U) (eta e U eta0) ≃*
            (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(f m).val, (f m).property.1⟩ = m.val) ∧
          (∀ m, P.pair.alpha.character (f m) =
            beta psi.realization.representation (upper e U) (eta e U eta0) ht m) := by
  have ht := multiplicity_transport e U eta0 theta psi hpull hs
  have hchar : ∀ x, theta x = psi (e x) := by
    intro x
    simpa only [VirtualFiberProduct.pullbackIrr_apply] using
      (congrArg (fun xi : Irr A => xi x) hpull).symm
  obtain ⟨_, P, f, hf, hbeta⟩ := SourceSelectorCoverR2.source_selector
    theta theta.realization.representation (fun n => congrFun theta.realization_character n)
    U eta0 hs hproduct hproper hfield hOmega hLower
  let Q := SelectorRealizationCoordinatesR3.transport e theta psi hchar P
  let f' : originalLower (upper e U) (eta e U eta0) ≃*
      (Q.normal ⊓ Q.lower : Subgroup Q.ambient) := (lowerEquiv e U eta0).symm.trans f
  refine ⟨ht, beta_field_of_pullback e U eta0 theta psi hpull hs ht,
    field_inclusion_transport e U eta0 theta psi hpull hs ht hfield,
    lower_lt_top e U eta0 hproper,
    OrdinarySelectorSupplementTransportR6.full_innerProduct_of_pullback
      e U eta0 theta psi hpull hproduct,
    betaRepresentation_irreducible psi.realization.representation _ _ ht,
    Q, f', ?_, ?_⟩
  · intro m
    change e (P.normalEquiv ⟨(f ((lowerEquiv e U eta0).symm m)).val,
      (f ((lowerEquiv e U eta0).symm m)).property.1⟩) = m.val
    rw [hf]
    exact congrArg Subtype.val ((lowerEquiv e U eta0).apply_symm_apply m)
  · intro m
    change P.pair.alpha.character (f ((lowerEquiv e U eta0).symm m)) = _
    rw [hbeta]
    simpa only [MulEquiv.apply_symm_apply] using
      beta_apply_of_pullback e U eta0 theta psi hpull hs ht ((lowerEquiv e U eta0).symm m)
end Assembly

section Constituents
variable {G H C : Type} [Group G] [Group H] [Group C]
  [Finite G] [Finite H] [Group.IsPerfect H]
  (delta : G →* C) (j : H →* G) (hj : Function.Injective j)
  (hker : delta.ker = j.range) (U : Subgroup H) (eta0 : Irr U)
  (rho : Irr G) (theta psi : Irr H)
  (htheta : Irr.LiesAbove j theta rho) (hpsi : Irr.LiesAbove j psi rho)
  (hs : characterInnerProduct (eta0 : U → ℂ)
    (theta.realization.representation.character ∘ U.subtype) = 1)
  (hproduct : InnerProduct (automorphisms theta) (lowerAutomorphisms theta U eta0))
  (hproper : originalLower U eta0 < ⊤)
  (hfield : theta.field ≤ (beta theta.realization.representation U eta0 hs).field)
  (hOmega : BrauerRealisationInput (cover theta))
  (hLower : BrauerRealisationInput (coverLower theta U eta0))

include htheta hpsi hproduct hproper hfield hOmega hLower in
theorem every_constituent_source_selector :
    ∃ g : G,
      let alpha := OrdinaryKernelSelectedConjugationR6.conjugation delta j hj hker g
      (eta alpha U eta0).field = eta0.field ∧
      ∃ ht : characterInnerProduct (eta alpha U eta0 : upper alpha U → ℂ)
          (psi.realization.representation.character ∘ (upper alpha U).subtype) = 1,
        (beta theta.realization.representation U eta0 hs).field =
          (beta psi.realization.representation (upper alpha U) (eta alpha U eta0) ht).field ∧
        psi.field ≤ (beta psi.realization.representation (upper alpha U) (eta alpha U eta0) ht).field ∧
        originalLower (upper alpha U) (eta alpha U eta0) < ⊤ ∧
        InnerProduct (automorphisms psi)
          (lowerAutomorphisms psi (upper alpha U) (eta alpha U eta0)) ∧
        Representation.IsIrreducible
          (betaRepresentation psi.realization.representation (upper alpha U) (eta alpha U eta0)) ∧
        ∃ P : CyclotomicMatchedPairRealization H psi.realization (automorphisms psi),
          ∃ f : originalLower (upper alpha U) (eta alpha U eta0) ≃*
              (P.normal ⊓ P.lower : Subgroup P.ambient),
            (∀ m, P.normalEquiv ⟨(f m).val, (f m).property.1⟩ = m.val) ∧
            (∀ m, P.pair.alpha.character (f m) =
              beta psi.realization.representation (upper alpha U) (eta alpha U eta0) ht m) := by
  obtain ⟨g, hg⟩ := OrdinaryKernelSelectedConjugationR6.constituents_pullback
    delta j hj hker rho theta psi htheta hpsi
  exact ⟨g, eta_field _ U eta0,
    source_selector_transport _ U eta0 theta psi hg hs hproduct hproper hfield hOmega hLower⟩
end Constituents
end Feit.OrdinarySelectorMatchedTransportR6
