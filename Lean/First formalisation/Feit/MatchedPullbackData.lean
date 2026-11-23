import Feit.CommonLiftPullback
import Feit.CommonLiftKernel
import Feit.MatchedRepresentationUnits

/-!
# Common-lift data from an actual matched pair

An explicit isomorphism identifies the normal subgroup of the acting group
with the normal subgroup in the matched pair. The specified action on that
subgroup is conjugation. Surjectivity onto the matched action image, not onto
the entire automorphism group, gives the actual pullback supplement. Its
factorisation and action compatibility are derived. The resulting associated
matrix systems require no extra kernel or centralizer premise.
-/

noncomputable section
namespace Feit.MatchedPullbackData

variable {Ω V : Type*} [Group Ω] [Finite Ω] [Group V]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]

/-- Transport the specified action group along the actual normal-group isomorphism. -/
def transportAction (e : N' ≃* N) : A →* MulAut N' :=
  (MulAut.congr e.symm).toMonoidHom.comp A.subtype

omit [Finite Ω] [N.Normal] [N'.Normal] in
theorem transportAction_apply (e : N' ≃* N) (a : A) (n : N') :
    transportAction e a n = e.symm ((a : MulAut N) (e n)) := rfl

omit [Finite Ω] [N.Normal] [N'.Normal] in
theorem transportAction_injective (e : N' ≃* N) :
    Function.Injective (transportAction (A := A) e) :=
  (MulAut.congr e.symm).injective.comp Subtype.val_injective

/-- The action is the actual conjugation action on the identified normal group. -/
def ConjugationCompatible (e : N' ≃* N) (c : V →* A) : Prop :=
  ∀ (v : V) (n : N'), (e.symm ((c v : MulAut N) (e n)) : V) =
    v * (n : V) * v⁻¹

/-- The lower group is literally the inverse image of the matched lower action image. -/
def lowerSubgroup (P : CyclotomicMatchedPairData N H theta A) (c : V →* A) : Subgroup V :=
  (H.map P.action).comap c

def normalEmbed (e : N' ≃* N) : N' →* Ω := N.subtype.comp e.toMonoidHom

omit [Finite Ω] [N.Normal] [N'.Normal] in
theorem normalEmbed_injective (e : N' ≃* N) : Function.Injective (normalEmbed e) :=
  Subtype.val_injective.comp e.injective

omit [Finite Ω] [N.Normal] [N'.Normal] in
theorem normalEmbed_range (e : N' ≃* N) : (normalEmbed e).range = N := by
  ext n
  constructor
  · rintro ⟨m, rfl⟩
    exact (e m).property
  · intro hn
    exact ⟨e.symm ⟨n, hn⟩, by simp [normalEmbed]⟩

def actionV (e : N' ≃* N) (c : V →* A) : V →* MulAut N' :=
  (transportAction e).comp c

def actionOmega (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) :
    Ω →* MulAut N' := (transportAction e).comp P.action

omit [N'.Normal] in
theorem actionOmega_conjugation (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (ω : Ω) (n : N') :
    normalEmbed e (actionOmega P e ω n) = ω * normalEmbed e n * ω⁻¹ := by
  change (e (e.symm ((P.action ω : MulAut N) (e n))) : Ω) = _
  rw [e.apply_symm_apply]
  exact P.action_conjugation ω (e n)

omit [N'.Normal] in
theorem actions_compatible (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (c : V →* A) (hc : ConjugationCompatible e c) (n : N') :
    actionOmega P e (normalEmbed e n) = actionV e c (n : V) := by
  apply MulEquiv.ext
  intro m
  apply normalEmbed_injective e
  rw [actionOmega_conjugation]
  have hinner : actionV e c (n : V) m = n * m * n⁻¹ :=
    Subtype.ext (hc (n : V) m)
  rw [hinner, map_mul, map_mul, map_inv]

omit [N'.Normal] in
theorem actions_mem_range (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (c : V →* A) (v : V) :
    actionV e c v ∈ (actionOmega P e).range := by
  obtain ⟨ω, hω⟩ := P.action_surjective (c v)
  exact ⟨ω, congrArg (transportAction e) hω⟩

omit [N'.Normal] in
theorem normalEmbed_factor (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (ω : Ω) :
    ∃ n : N', ∃ h : H, ω = normalEmbed e n * (h : Ω) := by
  obtain ⟨n, h, hω⟩ := P.geometry.factor ω
  exact ⟨e.symm n, h, by simpa [normalEmbed] using hω⟩

omit [N'.Normal] in
theorem actionOmega_kernel (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) : (actionOmega P e).ker = P.action.ker := by
  ext ω
  change transportAction e (P.action ω) = 1 ↔ P.action ω = 1
  constructor
  · intro h
    apply transportAction_injective e
    simpa only [map_one] using h
  · intro h
    rw [h, map_one]

omit [N'.Normal] in
theorem actionOmega_kernel_le (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) : (actionOmega P e).ker ≤ H := by
  rw [actionOmega_kernel]
  exact P.action_kernel_le_lower

omit [N'.Normal] in
/-- Transport of automorphisms does not change the literal action preimage. -/
theorem transported_lower_eq (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (c : V →* A) :
    (H.map (actionOmega P e)).comap (actionV e c) = lowerSubgroup P c := by
  ext v
  constructor
  · rintro ⟨h, hh, heq⟩
    exact ⟨h, hh, transportAction_injective e heq⟩
  · rintro ⟨h, hh, heq⟩
    exact ⟨h, hh, congrArg (transportAction e) heq⟩

/-- The raw image-based constructor supplies all pullback group geometry. -/
def transportedData (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (c : V →* A) (hc : ConjugationCompatible e c) :
    CommonLift.Data N' ((H.map (actionOmega P e)).comap (actionV e c)) H :=
  CommonLift.Data.ofPullbackOnImage (normalEmbed e) (normalEmbed_injective e)
    (actionV e c) (actionOmega P e) hc (actionOmega_conjugation P e)
    (actions_compatible P e c hc) (actions_mem_range P e c)
    (normalEmbed_factor P e) (actionOmega_kernel_le P e)

/-- Actual common-lift data with the lower group stated in the original action
image. No factorisation, lower compatibility or kernel identity is an input. -/
def data (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (c : V →* A) (hc : ConjugationCompatible e c) :
    CommonLift.Data N' (lowerSubgroup P c) H where
  embed := normalEmbed e
  embed_injective := normalEmbed_injective e
  actionV := actionV e c
  actionOmega := actionOmega P e
  conjugationV := hc
  conjugationOmega := actionOmega_conjugation P e
  action_embed := actions_compatible P e c hc
  cover := by
    intro v
    obtain ⟨n, u, hu⟩ := (transportedData P e c hc).cover v
    exact ⟨n, ⟨(u : V), (transported_lower_eq P e c).le u.property⟩, hu⟩
  lower_compat := by
    intro n
    have h := (transportedData P e c hc).lower_compat n
    change (n : V) ∈ (H.map (actionOmega P e)).comap (actionV e c) ↔ normalEmbed e n ∈ H at h
    rwa [transported_lower_eq] at h
  action_lift := by
    intro u
    exact (transportedData P e c hc).action_lift
      ⟨(u : V), (transported_lower_eq P e c).ge u.property⟩

theorem data_embed_range (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (c : V →* A) (hc : ConjugationCompatible e c) :
    (data P e c hc).embed.range = N := normalEmbed_range e

theorem data_actionOmega_kernel (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (c : V →* A) (hc : ConjugationCompatible e c) :
    (data P e c hc).actionOmega.ker = Subgroup.centralizer (N : Set Ω) :=
  (data P e c hc).actionOmega_kernel_of_range_eq N (data_embed_range P e c hc)

theorem centralizer_le_lower (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (c : V →* A) (hc : ConjugationCompatible e c) :
    Subgroup.centralizer (N' : Set V) ≤ lowerSubgroup P c := by
  rw [← (data P e c hc).actionV_kernel]
  intro v hv
  have hc1 : c v = 1 := by
    apply transportAction_injective e
    change transportAction e (c v) = 1 at hv
    simpa only [map_one] using hv
  change c v ∈ H.map P.action
  rw [hc1]
  exact (H.map P.action).one_mem

/-- The normal intersection is exactly the inverse image of the matched lower group. -/
theorem lower_normal_preimage (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (c : V →* A) (hc : ConjugationCompatible e c) :
    (lowerSubgroup P c).comap N'.subtype = H.comap (normalEmbed e) := by
  ext n
  exact (data P e c hc).lower_compat n

/-- The actual pulled-back lower subgroup remains proper. -/
theorem lowerSubgroup_lt_top (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (c : V →* A) (hc : ConjugationCompatible e c) :
    lowerSubgroup P c < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro htop
  have hNH : N ≤ H := by
    intro n hn
    have hmem : ((e.symm ⟨n, hn⟩ : N') : V) ∈ lowerSubgroup P c := by rw [htop]; trivial
    have he := ((data P e c hc).lower_compat (e.symm ⟨n, hn⟩)).mp hmem
    simpa [data, normalEmbed] using he
  exact (not_le_of_gt P.geometry.lower_proper) (le_inf le_rfl hNH)

/-- The actual upper associated system, with its kernel premise discharged. -/
def upperScalarRepresentation (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (c : V →* A) (hc : ConjugationCompatible e c) :
    AssociatedProjective.ScalarRepresentation
      (K := cyclotomicClosure) (ι := Fin P.upperDimension) (data P e c hc) :=
  P.associatedUpperScalarRepresentation (data P e c hc) (data_actionOmega_kernel P e c hc)

/-- The lower associated system shares the upper system's actual scalar character. -/
def lowerScalarRepresentation (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (c : V →* A) (hc : ConjugationCompatible e c) :
    AssociatedProjective.LowerScalarRepresentation (κ := Fin P.lowerDimension)
      (data P e c hc) (upperScalarRepresentation P e c hc) :=
  P.associatedLowerScalarRepresentation (data P e c hc) (data_actionOmega_kernel P e c hc)

end Feit.MatchedPullbackData
