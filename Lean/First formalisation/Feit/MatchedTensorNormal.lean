import Feit.MatchedRepresentationUnits
import Feit.MatchedTensorFixedness
import Feit.CharacterTransport
import Feit.CommonLiftKernel

/-!
# Actual irreducible normal factors for matched tensor representations

The cyclotomic matrices are mapped to complex matrices by the actual field
inclusion. Their normal restrictions afford the prescribed ordinary characters,
so one-sided character equivalence proves irreducibility. No automorphism of
all of C, no irreducibility of these restrictions, and no field-compositum
conclusion is assumed.
-/

noncomputable section
namespace Feit.MatchedTensorNormal

open Feit.MatchedTensorFixedness Feit.AssociatedProjective

abbrev coefficientInclusion : cyclotomicClosure →+* ℂ :=
  cyclotomicClosure.subtype

/-- An actual matrix-unit representation extended through the coefficient
field inclusion, acting on the same coordinate index set over C. -/
def complexMatrixRepresentation {G : Type*} [Group G] {d : ℕ}
    (R : G →* (Matrix (Fin d) (Fin d) cyclotomicClosure)ˣ) :
    Representation ℂ G (Fin d → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp
    ((Units.coeHom _).comp ((matrixUnitMap coefficientInclusion).comp R))

theorem complexMatrixRepresentation_character {G : Type*} [Group G] {d : ℕ}
    (R : G →* (Matrix (Fin d) (Fin d) cyclotomicClosure)ˣ) (g : G) :
    (complexMatrixRepresentation R).character g =
      coefficientInclusion (Matrix.trace (R g : Matrix (Fin d) (Fin d) cyclotomicClosure)) := by
  change LinearMap.trace ℂ _ (Matrix.toLin'
    ((R g : Matrix (Fin d) (Fin d) cyclotomicClosure).map coefficientInclusion)) = _
  rw [Matrix.trace_toLin'_eq, ← AddMonoidHom.map_trace]

theorem complexMatrixRepresentation_matrix {G : Type*} [Group G] {d : ℕ}
    (R : G →* (Matrix (Fin d) (Fin d) cyclotomicClosure)ˣ) (g : G) :
    LinearMap.toMatrixAlgEquiv' (complexMatrixRepresentation R g) =
      (matrixUnitMap coefficientInclusion (R g) : Matrix (Fin d) (Fin d) ℂ) :=
  LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _

/-- Character equality with an actual irreducible representation proves the
other representation irreducible; it is not an extra target hypothesis. -/
theorem isIrreducible_of_character_eq
    {G V W : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [Representation.IsIrreducible ρ] (hchar : ρ.character = σ.character) :
    Representation.IsIrreducible σ := by
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left ρ σ hchar
  let f := Representation.IntertwiningMap.equivLinearMapAsModule ρ σ e.toIntertwiningMap
  have hf : Function.Bijective f := e.toLinearEquiv.bijective
  apply (Representation.irreducible_iff_isSimpleModule_asModule σ).mpr
  exact IsSimpleModule.congr (LinearEquiv.ofBijective f hf).symm

variable {Ω : Type*} [Group Ω] [Finite Ω]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)}

/-- The actual lower normal inclusion. -/
def lowerNormalInclusion (N H : Subgroup Ω) : (N ⊓ H : Subgroup Ω) →* H :=
  Subgroup.inclusion inf_le_right

def upperNormalComplex (P : CyclotomicMatchedPairData N H theta A) :
    Representation ℂ N (Fin P.upperDimension → ℂ) :=
  (complexMatrixRepresentation P.upperMatrixUnits).comp N.subtype

def lowerNormalComplex (P : CyclotomicMatchedPairData N H theta A) :
    Representation ℂ (N ⊓ H : Subgroup Ω) (Fin P.lowerDimension → ℂ) :=
  (complexMatrixRepresentation P.lowerMatrixUnits).comp (lowerNormalInclusion N H)

theorem upperNormalComplex_character (P : CyclotomicMatchedPairData N H theta A) :
    (upperNormalComplex P).character = theta.character := by
  funext n
  change (complexMatrixRepresentation P.upperMatrixUnits).character (n : Ω) = _
  rw [complexMatrixRepresentation_character]
  change coefficientInclusion (Matrix.trace (cyclotomicRepresentationMatrix P.upper (n : Ω))) = _
  rw [cyclotomicRepresentationMatrix_trace]
  exact P.upper_affords n

theorem lowerNormalComplex_character (P : CyclotomicMatchedPairData N H theta A) :
    (lowerNormalComplex P).character = P.alpha.character := by
  funext m
  change (complexMatrixRepresentation P.lowerMatrixUnits).character
    (lowerNormalInclusion N H m) = _
  rw [complexMatrixRepresentation_character]
  change coefficientInclusion (Matrix.trace (cyclotomicRepresentationMatrix P.lower
    ⟨(m : Ω), m.property.2⟩)) = _
  rw [cyclotomicRepresentationMatrix_trace]
  exact P.lower_affords m

theorem upperNormalComplex_irreducible (P : CyclotomicMatchedPairData N H theta A) :
    Representation.IsIrreducible (upperNormalComplex P) := by
  let := theta.irreducible
  exact isIrreducible_of_character_eq theta.representation (upperNormalComplex P)
    (upperNormalComplex_character P).symm

theorem lowerNormalComplex_irreducible (P : CyclotomicMatchedPairData N H theta A) :
    Representation.IsIrreducible (lowerNormalComplex P) := by
  let := P.alpha.irreducible
  exact isIrreducible_of_character_eq P.alpha.representation (lowerNormalComplex P)
    (lowerNormalComplex_character P).symm

theorem upper_normal_matrix (P : CyclotomicMatchedPairData N H theta A) (n : N) :
    (matrixUnitMap coefficientInclusion (P.upperMatrixUnits (n : Ω)) :
      Matrix (Fin P.upperDimension) (Fin P.upperDimension) ℂ) =
        LinearMap.toMatrixAlgEquiv' (upperNormalComplex P n) :=
  (complexMatrixRepresentation_matrix P.upperMatrixUnits (n : Ω)).symm

theorem lower_normal_matrix (P : CyclotomicMatchedPairData N H theta A)
    (m : (N ⊓ H : Subgroup Ω)) :
    (matrixUnitMap coefficientInclusion (P.lowerMatrixUnits (lowerNormalInclusion N H m)) :
      Matrix (Fin P.lowerDimension) (Fin P.lowerDimension) ℂ) =
        LinearMap.toMatrixAlgEquiv' (lowerNormalComplex P m) :=
  (complexMatrixRepresentation_matrix P.lowerMatrixUnits (lowerNormalInclusion N H m)).symm

theorem upper_dimension_nonempty (P : CyclotomicMatchedPairData N H theta A) :
    Nonempty (Fin P.upperDimension) := ⟨⟨0, P.upperDimension_pos⟩⟩

theorem lower_dimension_nonempty (P : CyclotomicMatchedPairData N H theta A) :
    Nonempty (Fin P.lowerDimension) := ⟨⟨0, P.lowerDimension_pos⟩⟩

section CommonLift

variable {V : Type*} [Group V] {N₀ U : Subgroup V} [N₀.Normal]

/-- The common lift's actual normal embedding, with codomain the identified
normal subgroup of the matched pair. -/
def normalEmbedding (D : CommonLift.Data N₀ U H) (himage : D.embed.range = N) : N₀ →* N where
  toFun n := ⟨D.embed n, himage.le ⟨n, rfl⟩⟩
  map_one' := Subtype.ext D.embed.map_one
  map_mul' n m := Subtype.ext (D.embed.map_mul n m)

omit [Finite Ω] [N.Normal] in
theorem normalEmbedding_surjective (D : CommonLift.Data N₀ U H)
    (himage : D.embed.range = N) : Function.Surjective (normalEmbedding D himage) := by
  intro n
  obtain ⟨m, hm⟩ := himage.ge n.property
  exact ⟨m, Subtype.ext hm⟩

/-- The same normal embedding identifies the two lower normal intersections,
using the actual common-lift compatibility with the lower subgroup. -/
def lowerNormalEmbedding (D : CommonLift.Data N₀ U H) (himage : D.embed.range = N) :
    (N₀ ⊓ U : Subgroup V) →* (N ⊓ H : Subgroup Ω) where
  toFun m := ⟨D.embed ⟨(m : V), m.property.1⟩,
    himage.le ⟨⟨(m : V), m.property.1⟩, rfl⟩,
    (D.lower_compat ⟨(m : V), m.property.1⟩).mp m.property.2⟩
  map_one' := Subtype.ext D.embed.map_one
  map_mul' m n := Subtype.ext (D.embed.map_mul
    ⟨(m : V), m.property.1⟩ ⟨(n : V), n.property.1⟩)

omit [Finite Ω] [N.Normal] in
theorem lowerNormalEmbedding_surjective (D : CommonLift.Data N₀ U H)
    (himage : D.embed.range = N) : Function.Surjective (lowerNormalEmbedding D himage) := by
  intro m
  obtain ⟨n, hn⟩ := himage.ge m.property.1
  have hU : (n : V) ∈ U := (D.lower_compat n).mpr (by rw [hn]; exact m.property.2)
  exact ⟨⟨(n : V), n.property, hU⟩, Subtype.ext hn⟩

def upperNormalForLift (P : CyclotomicMatchedPairData N H theta A)
    (D : CommonLift.Data N₀ U H) (himage : D.embed.range = N) :
    Representation ℂ N₀ (Fin P.upperDimension → ℂ) :=
  (upperNormalComplex P).comp (normalEmbedding D himage)

def lowerNormalForLift (P : CyclotomicMatchedPairData N H theta A)
    (D : CommonLift.Data N₀ U H) (himage : D.embed.range = N) :
    Representation ℂ (N₀ ⊓ U : Subgroup V) (Fin P.lowerDimension → ℂ) :=
  (lowerNormalComplex P).comp (lowerNormalEmbedding D himage)

theorem upperNormalForLift_irreducible (P : CyclotomicMatchedPairData N H theta A)
    (D : CommonLift.Data N₀ U H) (himage : D.embed.range = N) :
    Representation.IsIrreducible (upperNormalForLift P D himage) :=
  (isIrreducible_comp_iff_of_surjective _ _ (normalEmbedding_surjective D himage)).mpr
    (upperNormalComplex_irreducible P)

theorem lowerNormalForLift_irreducible (P : CyclotomicMatchedPairData N H theta A)
    (D : CommonLift.Data N₀ U H) (himage : D.embed.range = N) :
    Representation.IsIrreducible (lowerNormalForLift P D himage) :=
  (isIrreducible_comp_iff_of_surjective _ _ (lowerNormalEmbedding_surjective D himage)).mpr
    (lowerNormalComplex_irreducible P)

/-- The actual lower ordinary character after identifying the normal image. -/
def lowerCharacterForLift (P : CyclotomicMatchedPairData N H theta A)
    (D : CommonLift.Data N₀ U H) (himage : D.embed.range = N) :
    OrdinaryIrreducibleCharacter (N₀ ⊓ U : Subgroup V) :=
  P.alpha.pullback (lowerNormalEmbedding D himage) (lowerNormalEmbedding_surjective D himage)

theorem lowerCharacterForLift_field (P : CyclotomicMatchedPairData N H theta A)
    (D : CommonLift.Data N₀ U H) (himage : D.embed.range = N) :
    (lowerCharacterForLift P D himage).field = P.alpha.field :=
  P.alpha.pullback_field _ (lowerNormalEmbedding_surjective D himage)

theorem lowerNormalForLift_character (P : CyclotomicMatchedPairData N H theta A)
    (D : CommonLift.Data N₀ U H) (himage : D.embed.range = N) :
    (lowerNormalForLift P D himage).character = (lowerCharacterForLift P D himage).character := by
  funext m
  exact congrFun (lowerNormalComplex_character P) (lowerNormalEmbedding D himage m)

/-- Exact normal matrix restriction of the actual associated upper system. -/
theorem associated_upper_normal_matrix (P : CyclotomicMatchedPairData N H theta A)
    (D : CommonLift.Data N₀ U H) (himage : D.embed.range = N) (n : N₀) :
    (matrixUnitMap coefficientInclusion
      ((P.associatedUpperScalarRepresentation D (D.actionOmega_kernel_of_range_eq N himage)).projective D (n : V)) :
        Matrix (Fin P.upperDimension) (Fin P.upperDimension) ℂ) =
      LinearMap.toMatrixAlgEquiv' (upperNormalForLift P D himage n) := by
  rw [ScalarRepresentation.projective_normal]
  exact upper_normal_matrix P (normalEmbedding D himage n)

/-- Exact normal matrix restriction of the actual associated lower system. -/
theorem associated_lower_normal_matrix (P : CyclotomicMatchedPairData N H theta A)
    (D : CommonLift.Data N₀ U H) (himage : D.embed.range = N)
    (m : (N₀ ⊓ U : Subgroup V)) :
    (matrixUnitMap coefficientInclusion
      ((P.associatedLowerScalarRepresentation D (D.actionOmega_kernel_of_range_eq N himage)).projective D
        (P.associatedUpperScalarRepresentation D (D.actionOmega_kernel_of_range_eq N himage))
        ⟨(m : V), m.property.2⟩) :
        Matrix (Fin P.lowerDimension) (Fin P.lowerDimension) ℂ) =
      LinearMap.toMatrixAlgEquiv' (lowerNormalForLift P D himage m) := by
  rw [LowerScalarRepresentation.projective_normal D _ _
    ⟨(m : V), m.property.1⟩ m.property.2]
  exact lower_normal_matrix P (lowerNormalEmbedding D himage m)

/-- Literal trace affordance of the lower tensor yields homogeneous normal
restriction. The multiplicity is the actual size of the multiplicity matrices;
no homogeneous-character conclusion is an input. -/
theorem lower_tensor_character_homogeneous (P : CyclotomicMatchedPairData N H theta A)
    (D : CommonLift.Data N₀ U H) (himage : D.embed.range = N)
    {b : ℕ} (B : V ⧸ N₀ → (Matrix (Fin b) (Fin b) cyclotomicClosure)ˣ)
    (hB1 : B 1 = 1) (ψ : OrdinaryIrreducibleCharacter U)
    (haffords : ∀ u : U, ψ.character u = coefficientInclusion
      (Matrix.trace ((P.associatedLowerScalarRepresentation D
        (D.actionOmega_kernel_of_range_eq N himage)).projective D
        (P.associatedUpperScalarRepresentation D (D.actionOmega_kernel_of_range_eq N himage)) u :
          Matrix (Fin P.lowerDimension) (Fin P.lowerDimension) cyclotomicClosure) *
        Matrix.trace (B (QuotientGroup.mk' N₀ (u : V)) : Matrix (Fin b) (Fin b) cyclotomicClosure)))
    (m : (N₀ ⊓ U : Subgroup V)) :
    ψ.character ⟨(m : V), m.property.2⟩ =
      (b : ℂ) * (lowerCharacterForLift P D himage).character m := by
  rw [haffords]
  have hq : QuotientGroup.mk' N₀ (m : V) = 1 :=
    (QuotientGroup.eq_one_iff (m : V)).mpr m.property.1
  rw [hq, hB1, Units.val_one, Matrix.trace_one, Fintype.card_fin, map_mul, map_natCast]
  rw [LowerScalarRepresentation.projective_normal D _ _
    ⟨(m : V), m.property.1⟩ m.property.2]
  have htrace := P.lower_affords (lowerNormalEmbedding D himage m)
  change coefficientInclusion (Matrix.trace (cyclotomicRepresentationMatrix P.lower _)) *
    (b : ℂ) = _
  rw [cyclotomicRepresentationMatrix_trace]
  exact (mul_comm _ _).trans (congrArg (fun z : ℂ => (b : ℂ) * z) htrace)

end CommonLift
end Feit.MatchedTensorNormal
