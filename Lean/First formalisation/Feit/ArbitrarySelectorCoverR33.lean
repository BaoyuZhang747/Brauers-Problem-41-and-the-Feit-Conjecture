import Feit.InvariantLowerCyclotomicModelR13
import Feit.SelfNormalizingSelectorR6

/-! The actual finite cover for arbitrary finite N in cla:isotypic-restriction.
The original selector geometry is retained, but the existing finite-factor
construction replaces the former perfect-group-only provider. The genuine
extension acts on the original representation space and induces precisely the
original automorphism stabilizer. No cover or extension is a supplied input. -/

noncomputable section
namespace Feit.ArbitrarySelectorCoverR33

open SelectorStabilizerGeometryR2

variable {N V : Type} [Group N] [Finite N]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr N) (R : Representation ℂ N V) [Representation.IsIrreducible R]
  (hχ : ∀ n, R.character n = χ n)

abbrev Base := SelectorAutomorphismGeometryR2.Ambient (automorphisms χ)
abbrev baseNormal := SelectorAutomorphismGeometryR2.normal (automorphisms χ)
abbrev baseNormalEquiv := SelectorAutomorphismGeometryR2.normalEquiv (automorphisms χ)

def normalRepresentation : Representation ℂ (baseNormal χ) V :=
  R.comp (baseNormalEquiv χ).symm.toMonoidHom

instance normalRepresentation_irreducible :
    Representation.IsIrreducible (normalRepresentation χ R) :=
  (isIrreducible_comp_iff_of_surjective R (baseNormalEquiv χ).symm.toMonoidHom
    (baseNormalEquiv χ).symm.surjective).mpr inferInstance

include hχ in
omit [Finite N] [FiniteDimensional ℂ V] [Nontrivial V]
  [Representation.IsIrreducible R] in
theorem normalRepresentation_invariant (a : Base χ) (n : baseNormal χ) :
    (normalRepresentation χ R).character (conjugationAction (baseNormal χ) a n) =
      (normalRepresentation χ R).character n := by
  change R.character ((baseNormalEquiv χ).symm (conjugationAction (baseNormal χ) a n)) =
    R.character ((baseNormalEquiv χ).symm n)
  have ha : (baseNormalEquiv χ).symm (conjugationAction (baseNormal χ) a n) =
      SelectorAutomorphismGeometryR2.action (automorphisms χ) a ((baseNormalEquiv χ).symm n) := by
    change _ = (baseNormalEquiv χ).symm
      (conjugationAction (baseNormal χ) a ((baseNormalEquiv χ) ((baseNormalEquiv χ).symm n)))
    rw [MulEquiv.apply_symm_apply]
  rw [ha, hχ, hχ]
  apply automorphisms_fixed χ
    ⟨SelectorAutomorphismGeometryR2.action (automorphisms χ) a, ?_⟩
  exact (SelectorAutomorphismGeometryR2.action_range (automorphisms χ)
    (inner_le_automorphisms χ)).le ⟨a, rfl⟩

abbrev cocycle := InvariantLowerFiniteCoverR13.cocycle (baseNormal χ)
  (normalRepresentation χ R) (normalRepresentation_invariant χ R hχ)

abbrev Cover := InvariantLowerFiniteCoverR13.Cover (baseNormal χ)
  (normalRepresentation χ R) (normalRepresentation_invariant χ R hχ)

def embedding : N →* Cover χ R hχ :=
  (CentralCocycleExtension.normalInclusion (baseNormal χ) (cocycle χ R hχ)).comp
    (baseNormalEquiv χ).toMonoidHom

theorem embedding_injective : Function.Injective (embedding χ R hχ) :=
  (CentralCocycleExtension.normalInclusion_injective (baseNormal χ) (cocycle χ R hχ)).comp
    (baseNormalEquiv χ).injective

abbrev normal : Subgroup (Cover χ R hχ) :=
  CentralCocycleExtension.normal (baseNormal χ) (cocycle χ R hχ)

theorem normal_eq_range : normal χ R hχ = (embedding χ R hχ).range := by
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨m, rfl⟩ := (baseNormalEquiv χ).surjective n
    exact ⟨m, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨baseNormalEquiv χ n, rfl⟩

def action : Cover χ R hχ →* MulAut N :=
  (SelectorAutomorphismGeometryR2.action (automorphisms χ)).comp
    (CentralCocycleExtension.projection (baseNormal χ) (cocycle χ R hχ))

@[simp] theorem action_embedding (n : N) :
    action χ R hχ (embedding χ R hχ n) = MulAut.conj n :=
  SelectorAutomorphismGeometryR2.action_inl (automorphisms χ) n

theorem action_range : (action χ R hχ).range = automorphisms χ := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact (SelectorAutomorphismGeometryR2.action_range (automorphisms χ)
      (inner_le_automorphisms χ)).le ⟨x.base, rfl⟩
  · intro a ha
    exact ⟨⟨1, SemidirectProduct.inr ⟨a, ha⟩⟩,
      SelectorAutomorphismGeometryR2.action_inr (automorphisms χ) ⟨a, ha⟩⟩

theorem conjugation_embedding (g : Cover χ R hχ) (n : N) :
    g * embedding χ R hχ n * g⁻¹ = embedding χ R hχ (action χ R hχ g n) := by
  rw [embedding, MonoidHom.comp_apply,
    CentralCocycleExtension.conjugation_normal]
  change CentralCocycleExtension.normalInclusion _ _ _ =
    CentralCocycleExtension.normalInclusion _ _ _
  congr 1
  change conjugationAction (baseNormal χ) g.base (baseNormalEquiv χ n) =
    (baseNormalEquiv χ) ((baseNormalEquiv χ).symm
      (conjugationAction (baseNormal χ) g.base (baseNormalEquiv χ n)))
  exact (MulEquiv.apply_symm_apply _ _).symm

def lower (U : Subgroup N) (η : Irr U) : Subgroup (Cover χ R hχ) :=
  (lowerAutomorphisms χ U η).comap (action χ R hχ)

theorem lower_eq_preimage (U : Subgroup N) (η : Irr U) :
    lower χ R hχ U η = CentralCocycleExtension.lower (baseNormal χ) (cocycle χ R hχ)
      (SelectorAutomorphismGeometryR2.lower (automorphisms χ) (lowerAutomorphisms χ U η)) := rfl

theorem normal_sup_lower (U : Subgroup N) (η : Irr U)
    (hproduct : SelectorAutomorphismGeometryR2.InnerProduct
      (automorphisms χ) (lowerAutomorphisms χ U η)) :
    normal χ R hχ ⊔ lower χ R hχ U η = ⊤ := by
  rw [lower_eq_preimage]
  exact CentralCocycleExtension.normal_sup_lower (baseNormal χ) (cocycle χ R hχ)
    (SelectorAutomorphismGeometryR2.lower (automorphisms χ) (lowerAutomorphisms χ U η))
    (SelectorAutomorphismGeometryR2.normal_sup_lower _ _ (inner_le_automorphisms χ) hproduct)

@[simp] theorem embedding_mem_lower (U : Subgroup N) (η : Irr U) (n : N) :
    embedding χ R hχ n ∈ lower χ R hχ U η ↔ n ∈ originalLower U η := by
  change action χ R hχ (embedding χ R hχ n) ∈ lowerAutomorphisms χ U η ↔ _
  rw [action_embedding]
  change n ∈ SelectorAutomorphismGeometryR2.originalLower (lowerAutomorphisms χ U η) ↔ _
  rw [inner_preimage_eq_originalLower]

theorem normal_inf_lower (U : Subgroup N) (η : Irr U) :
    normal χ R hχ ⊓ lower χ R hχ U η = (originalLower U η).map (embedding χ R hχ) := by
  ext x
  constructor
  · rintro ⟨hn, hx⟩
    rw [normal_eq_range] at hn
    obtain ⟨n, rfl⟩ := hn
    exact ⟨n, (embedding_mem_lower χ R hχ U η n).mp hx, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨⟨baseNormalEquiv χ n, rfl⟩, (embedding_mem_lower χ R hχ U η n).mpr hn⟩

theorem centralizer_le_lower (U : Subgroup N) (η : Irr U) :
    Subgroup.centralizer (normal χ R hχ : Set (Cover χ R hχ)) ≤ lower χ R hχ U η := by
  rw [lower_eq_preimage]
  exact CentralCocycleExtension.centralizer_normal_le_lower (baseNormal χ) (cocycle χ R hχ)
    (SelectorAutomorphismGeometryR2.lower (automorphisms χ) (lowerAutomorphisms χ U η))
    (SelectorAutomorphismGeometryR2.centralizer_le_lower _ _)

abbrev complexInclusion := InvariantLowerFiniteCoverR13.complexInclusion (baseNormal χ)
  (normalRepresentation χ R) (normalRepresentation_invariant χ R hχ)

abbrev projective := InvariantLowerFiniteCoverR13.originalProjective (baseNormal χ)
  (normalRepresentation χ R) (normalRepresentation_invariant χ R hχ)

abbrev representation : Representation ℂ (Cover χ R hχ) V :=
  CocycleLinearization.representation (baseNormal χ) (cocycle χ R hχ)
    (complexInclusion χ R hχ) (projective χ R hχ)
    (InvariantLowerFiniteCoverR13.original_one _ _ _)
    (InvariantLowerFiniteCoverR13.original_mul _ _ _)

@[simp] theorem representation_normal (n : baseNormal χ) :
    representation χ R hχ
      (CentralCocycleExtension.normalInclusion (baseNormal χ) (cocycle χ R hχ) n) =
        normalRepresentation χ R n :=
  CocycleLinearization.representation_normal (baseNormal χ) (cocycle χ R hχ)
    (complexInclusion χ R hχ) (projective χ R hχ)
    (InvariantLowerFiniteCoverR13.original_one _ _ _)
    (InvariantLowerFiniteCoverR13.original_mul _ _ _) (normalRepresentation χ R)
    (InvariantLowerFiniteCoverR13.original_normal _ _ _) n

theorem representation_comp_normal :
    (representation χ R hχ).comp
      (CentralCocycleExtension.normalInclusion (baseNormal χ) (cocycle χ R hχ)) =
        normalRepresentation χ R := MonoidHom.ext (representation_normal χ R hχ)

instance normal_restriction_irreducible : Representation.IsIrreducible
    ((representation χ R hχ).comp (normal χ R hχ).subtype) := by
  let e := CentralCocycleExtension.normalEquiv (baseNormal χ) (cocycle χ R hχ)
  have he : ((representation χ R hχ).comp
      (normal χ R hχ).subtype).comp e.toMonoidHom = normalRepresentation χ R := by
    exact representation_comp_normal χ R hχ
  let : Representation.IsIrreducible (((representation χ R hχ).comp
      (normal χ R hχ).subtype).comp e.toMonoidHom) := he.symm ▸ inferInstance
  exact WreathTensor.irreducible_of_comp _ e.toMonoidHom

instance representation_irreducible : Representation.IsIrreducible (representation χ R hχ) :=
  WreathTensor.irreducible_of_comp _ (normal χ R hχ).subtype

@[simp] theorem representation_embedding (n : N) :
    representation χ R hχ (embedding χ R hχ n) = R n := by
  rw [embedding, MonoidHom.comp_apply, representation_normal]
  change R ((baseNormalEquiv χ).symm (baseNormalEquiv χ n)) = R n
  rw [MulEquiv.symm_apply_apply]

/-- Actual cover operators implement exactly the prescribed original action. -/
theorem representation_intertwines (g : Cover χ R hχ) (n : N) :
    representation χ R hχ g * R n = R (action χ R hχ g n) * representation χ R hχ g := by
  rw [← representation_embedding χ R hχ n,
    ← representation_embedding χ R hχ (action χ R hχ g n), ← map_mul, ← map_mul]
  exact congrArg (representation χ R hχ)
    ((mul_inv_eq_iff_eq_mul).mp (conjugation_embedding χ R hχ g n))

def lowerAction (U : Subgroup N) (η : Irr U) :
    lower χ R hχ U η →* lowerAutomorphisms χ U η :=
  (action χ R hχ).restrict (fun _ hg => hg)

@[simp] theorem lowerAction_val (U : Subgroup N) (η : Irr U)
    (g : lower χ R hχ U η) : (lowerAction χ R hχ U η g : MulAut N) =
      action χ R hχ g.val := rfl

def lowerSubgroupAction (U : Subgroup N) (η : Irr U) :
    lower χ R hχ U η →* MulAut U :=
  (lowerRestriction χ U η).comp (lowerAction χ R hχ U η)

@[simp] theorem lowerSubgroupAction_val (U : Subgroup N) (η : Irr U)
    (g : lower χ R hχ U η) (u : U) :
    (lowerSubgroupAction χ R hχ U η g u : N) = action χ R hχ g.val u := rfl

theorem lowerSubgroupAction_eta (U : Subgroup N) (η : Irr U)
    (g : lower χ R hχ U η) (u : U) :
    η (lowerSubgroupAction χ R hχ U η g u) = η u :=
  lower_eta_fixed χ U η (lowerAction χ R hχ U η g) u

theorem intersection_proper (U : Subgroup N) (η : Irr U)
    (hproper : originalLower U η < ⊤) :
    normal χ R hχ ⊓ lower χ R hχ U η < normal χ R hχ := by
  apply lt_of_le_of_ne inf_le_left
  intro heq
  apply hproper.ne
  apply top_unique
  intro n _
  apply (embedding_mem_lower χ R hχ U η n).mp
  have hn : embedding χ R hχ n ∈ normal χ R hχ ⊓ lower χ R hχ U η := by
    rw [heq]
    exact ⟨baseNormalEquiv χ n, rfl⟩
  exact hn.2

abbrev centralizerCharacter :
    Subgroup.centralizer (normal χ R hχ : Set (Cover χ R hχ)) →* ℂˣ :=
  CentralizerScalar.character (normal χ R hχ) (representation χ R hχ)

theorem representation_centralizer
    (c : Subgroup.centralizer (normal χ R hχ : Set (Cover χ R hχ))) :
    representation χ R hχ c.val =
      (centralizerCharacter χ R hχ c : ℂ) • (1 : Module.End ℂ V) :=
  CentralizerScalar.representation_eq_scalar (normal χ R hχ) (representation χ R hχ) c

end Feit.ArbitrarySelectorCoverR33
