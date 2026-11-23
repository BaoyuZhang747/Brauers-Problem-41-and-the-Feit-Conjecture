import Feit.MatchedTensorNormal
import Feit.CyclicIrreducibleExtension
import Feit.IrrGaloisActions

/-!
# Full characters of a concrete cyclotomic matched pair

The two characters are obtained from the same upper and lower matrices. Their
irreducibility follows from the already proved normal restrictions, and their
joint coefficient return uses the same quotient character supplied by the
concrete matched pair. This is an output construction, not a new cited input.
-/

noncomputable section
set_option Elab.async false
namespace Feit.MatchedPairJointCharactersR33

open Feit.MatchedTensorNormal

variable {Ω : Type*} [Group Ω] [Finite Ω]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)}

/-- Actual full characters, with the traces and joint returns of the same pair. -/
structure Witnesses (P : CyclotomicMatchedPairData N H theta A)
    (hBA : BrauerRealisationInput Ω) (hBH : BrauerRealisationInput H) where
  X : Irr Ω
  Y : Irr H
  upper_trace : ∀ a : Ω, X a = (P.upper.character a : ℂ)
  lower_trace : ∀ h : H, Y h = (P.lower.character h : ℂ)
  upper_normal : ∀ n : N, X (n : Ω) = theta.character n
  lower_normal : ∀ m : (N ⊓ H : Subgroup Ω),
    Y ⟨(m : Ω), m.property.2⟩ = P.alpha.character m
  joint_returns : ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
    FixesFieldInCyclotomicClosure P.alpha.field tau →
    ∃ ell : Ω ⧸ N →* ℂˣ,
      Irr.galoisConjugate hBA tau X =
        X.twist (ell.comp (QuotientGroup.mk' N)) ∧
      Irr.galoisConjugate hBH tau Y =
        Y.twist (ell.comp ((QuotientGroup.mk' N).comp H.subtype))

/-- Complexification of the existing pair produces the full ordinary witnesses. -/
theorem exists_witnesses (P : CyclotomicMatchedPairData N H theta A)
    (hBA : BrauerRealisationInput Ω) (hBH : BrauerRealisationInput H) :
    Nonempty (Witnesses P hBA hBH) := by
  classical
  let Ru := complexMatrixRepresentation P.upperMatrixUnits
  let Rl := complexMatrixRepresentation P.lowerMatrixUnits
  letI : Nonempty (Fin P.upperDimension) := upper_dimension_nonempty P
  letI : Nonempty (Fin P.lowerDimension) := lower_dimension_nonempty P
  letI : Representation.IsIrreducible (Ru.comp N.subtype) :=
    upperNormalComplex_irreducible P
  have hRu : Representation.IsIrreducible Ru :=
    CyclicIrreducibleExtension.irreducible_of_restriction N Ru
  let e : (N.subgroupOf H) ≃* (N ⊓ H : Subgroup Ω) :=
    { toFun := fun m => ⟨(m.1 : Ω), m.2, m.1.property⟩
      invFun := fun m => ⟨⟨(m : Ω), m.property.2⟩, m.property.1⟩
      left_inv := by intro m; rfl
      right_inv := by intro m; rfl
      map_mul' := by intro m n; rfl }
  letI : Representation.IsIrreducible (Rl.comp (N.subgroupOf H).subtype) := by
    change Representation.IsIrreducible ((lowerNormalComplex P).comp e.toMonoidHom)
    exact (isIrreducible_comp_iff_of_surjective _ _ e.surjective).mpr
      (lowerNormalComplex_irreducible P)
  have hRl : Representation.IsIrreducible Rl :=
    CyclicIrreducibleExtension.irreducible_of_restriction (N.subgroupOf H) Rl
  let X0 : OrdinaryIrreducibleCharacter Ω :=
    { dimension := P.upperDimension, representation := Ru, irreducible := hRu }
  let Y0 : OrdinaryIrreducibleCharacter H :=
    { dimension := P.lowerDimension, representation := Rl, irreducible := hRl }
  let X : Irr Ω := Irr.ofOrdinary X0
  let Y : Irr H := Irr.ofOrdinary Y0
  have hX (a : Ω) : X a = (P.upper.character a : ℂ) := by
    change (complexMatrixRepresentation P.upperMatrixUnits).character a = _
    rw [complexMatrixRepresentation_character]
    change coefficientInclusion
      (Matrix.trace (cyclotomicRepresentationMatrix P.upper a)) = _
    exact congrArg coefficientInclusion (cyclotomicRepresentationMatrix_trace P.upper a)
  have hY (h : H) : Y h = (P.lower.character h : ℂ) := by
    change (complexMatrixRepresentation P.lowerMatrixUnits).character h = _
    rw [complexMatrixRepresentation_character]
    change coefficientInclusion
      (Matrix.trace (cyclotomicRepresentationMatrix P.lower h)) = _
    exact congrArg coefficientInclusion (cyclotomicRepresentationMatrix_trace P.lower h)
  have hXc (a : Ω) : X.closureValue a = P.upper.character a :=
    Subtype.ext ((Irr.closureValue_coe X a).trans (hX a))
  have hYc (h : H) : Y.closureValue h = P.lower.character h :=
    Subtype.ext ((Irr.closureValue_coe Y h).trans (hY h))
  refine ⟨{ X := X, Y := Y, upper_trace := hX, lower_trace := hY, upper_normal := ?_, lower_normal := ?_, joint_returns := ?_ }⟩
  · intro n
    exact (hX (n : Ω)).trans (P.upper_affords n)
  · intro m
    exact (hY ⟨(m : Ω), m.property.2⟩).trans (P.lower_affords m)
  · intro tau hfix
    let ell : Ω ⧸ N →* ℂˣ :=
      (Units.map cyclotomicClosure.subtype.toMonoidHom).comp
        (P.coefficientReturn tau hfix).returnCharacter
    refine ⟨ell, ?_, ?_⟩
    · apply Irr.ext
      intro a
      rw [Irr.galoisConjugate_apply, hXc, Irr.twist_apply, hX]
      rw [(P.coefficient_trace_returns tau hfix a (1 : H)).1]
      simp only [ell, IntermediateField.coe_mul, MonoidHom.comp_apply, Units.coe_map]
      rfl
    · apply Irr.ext
      intro h
      rw [Irr.galoisConjugate_apply, hYc, Irr.twist_apply, hY]
      rw [(P.coefficient_trace_returns tau hfix (1 : Ω) h).2]
      simp only [ell, IntermediateField.coe_mul, MonoidHom.comp_apply, Units.coe_map]
      rfl

end Feit.MatchedPairJointCharactersR33
