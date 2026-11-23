import Feit.G2CoxeterLocalUpperR29
import Feit.LocalGlobalSemidirectTheorem
import Mathlib.Algebra.Algebra.Hom.Rat

/-! The prescribed completion model is retained through the local upper
construction. Extend its embedding on the whole finite coefficient field E,
then convert the same character extension into the literal LocalReturns
equation. Neither the embedding nor the extension is changed with sigma. -/
noncomputable section
namespace Feit.G2CoxeterLocalModelR29
open NumberField IsDedekindDomain
open LocalGlobalFiniteCharacterReturns CyclicAutomorphismAmbient

variable (E : IntermediateField ℚ ℂ) [NumberField E]
  (K : IntermediateField ℚ E) [NumberField K]
  {v : HeightOneSpectrum (𝓞 K)} (M : CyclotomicLocalKummer.LocalModel K E v)

local instance closureCharZero : CharZero M.closure :=
  charZero_of_injective_ringHom M.coefficientEmbedding.injective

local instance completionCharZero : CharZero (v.adicCompletion K) :=
  charZero_of_injective_ringHom (algebraMap K (v.adicCompletion K)).injective

local instance closureIsAlgClosed : IsAlgClosed M.closure :=
  IsAlgClosure.isAlgClosed (v.adicCompletion K)

/-- The original coefficient map agrees with the actual completion map on K. -/
theorem coefficientEmbedding_base (x : K) :
    M.coefficientEmbedding (algebraMap K E x) =
      algebraMap (v.adicCompletion K) M.closure (algebraMap K (v.adicCompletion K) x) := by
  letI : Algebra (v.adicCompletion K) (M.place.adicCompletion E) :=
    M.completion.completionMap.toAlgebra
  change M.embedding (algebraMap E (M.place.adicCompletion E) (algebraMap K E x)) = _
  rw [← M.completion.completionMap_commutes]
  exact M.embedding.commutes _

/-- Compatibility is with all E, including every ambient character value and
the same alpha; it is stronger than compatibility only on the base field. -/
theorem exists_coefficient_embedding (hE : E ≤ cyclotomicClosure) :
    ∃ j : cyclotomicClosure →ₐ[ℚ] M.closure,
      ∀ x : E, j (IntermediateField.inclusion hE x) = M.coefficientEmbedding x := by
  obtain ⟨j, hj⟩ := LocalCyclotomicRestrictionR29.exists_compatible_embedding E
    M.coefficientEmbedding.toRatAlgHom
  refine ⟨j, ?_⟩
  intro x
  exact hj (IntermediateField.inclusion hE x) x.property

variable (hE : E ≤ cyclotomicClosure)
  (j : cyclotomicClosure →ₐ[ℚ] M.closure)
  (hj : ∀ x : E, j (IntermediateField.inclusion hE x) = M.coefficientEmbedding x)

include hj in
theorem compatible_base (x : K) :
    j (IntermediateField.inclusion hE (algebraMap K E x)) =
      algebraMap (v.adicCompletion K) M.closure (algebraMap K (v.adicCompletion K) x) :=
  (hj _).trans (coefficientEmbedding_base E K M x)

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] (theta : Irr N)
  (hvalues : ∀ Y : Irr A, Y.field ≤ E)
  (g : A ⧸ N) (hg : ∀ x : A ⧸ N, x ∈ Subgroup.zpowers g)
  (alpha : cyclotomicClosureˣ) (halphaE : ((alpha : cyclotomicClosure) : ℂ) ∈ E)

include hj in
theorem value_embedding (Y : Irr A) (a : A) :
    j (Y.closureValue a) = M.coefficientEmbedding (value E Y (hvalues Y) a) := by
  rw [← value_inclusion E hE Y (hvalues Y) a, hj]

include hj in
theorem alpha_embedding :
    j (alpha : cyclotomicClosure) = M.coefficientEmbedding (unit E alpha halphaE : E) := by
  rw [← unit_inclusion E hE alpha halphaE, hj]

include hj in
/-- The same actual character return becomes the prescribed local scalar
equation, with the original quotient exponent and without dividing by traces. -/
theorem localReturns_of_return (hA : BrauerRealisationInput A)
    (Y : CharacterExtensions N theta)
    (ell : (M.closure ≃ₐ[v.adicCompletion K] M.closure) → A ⧸ N →* cyclotomicClosureˣ)
    (hell : ∀ tau, ell tau g = CyclotomicKummerCocycle.ratio alpha
      (LocalCyclotomicRestrictionR29.localRestriction j tau))
    (hreturn : ∀ tau,
      Irr.galoisConjugate hA (LocalCyclotomicRestrictionR29.localRestriction j tau) Y.val =
        Y.val.twist ((CuspidalSignedVirtualBridgeR29.complexLine (ell tau)).comp
          (QuotientGroup.mk' N))) :
    M.LocalReturns
      (fun Z : CharacterExtensions N theta => value E Z.val (hvalues Z.val))
      (unit E alpha halphaE : E) (CyclicKummerCharacterEquations.exponent N g hg) := by
  refine ⟨Y, ?_⟩
  intro tau a
  have hq : LocalCyclotomicRestrictionR29.localRestriction j tau (Y.val.closureValue a) =
      (ell tau (QuotientGroup.mk' N a) : cyclotomicClosure) * Y.val.closureValue a := by
    apply Subtype.ext
    have hv := congrArg (fun Z : Irr A => Z a) (hreturn tau)
    simpa only [Irr.galoisConjugate_apply, Irr.twist_apply,
      CuspidalSignedVirtualBridgeR29.complexLine, MonoidHom.comp_apply, Units.coe_map,
      IntermediateField.coe_mul, Irr.closureValue_coe] using! hv
  have hl : j (ell tau (QuotientGroup.mk' N a) : cyclotomicClosure) =
      (tau (j (alpha : cyclotomicClosure)) / j (alpha : cyclotomicClosure)) ^
        CyclicKummerCharacterEquations.exponent N g hg a := by
    rw [← CyclicKummerCharacterEquations.generator_zpow_exponent N g hg a,
      map_zpow, hell, Units.val_zpow_eq_zpow_val, map_zpow₀,
      CyclotomicKummerCocycle.ratio_val, LocalCyclotomicRestrictionR29.localRestriction_ratio]
  have hp : tau (j (Y.val.closureValue a)) = j (Y.val.closureValue a) *
      (tau (j (alpha : cyclotomicClosure)) / j (alpha : cyclotomicClosure)) ^
        CyclicKummerCharacterEquations.exponent N g hg a := by
    rw [← LocalCyclotomicRestrictionR29.localRestriction_commutes, hq, map_mul, hl, mul_comm]
  rw [value_embedding E K M hE j hj hvalues Y.val a,
    alpha_embedding E K M hE j hj alpha halphaE] at hp
  exact hp

open EndomorphismFixedPeriodR11 G2CoxeterOriginalGalleryR29
variable {X Borels : Type*} [Group X] {sigma : X →* X} {f : ℕ} {hr : 0 < 2 * f}
  [Finite (fixed sigma (2 * f))]
  (D : Geometry (B := Borels) sigma f hr)
  {W : Type*} [AddCommGroup W] [Module (v.adicCompletion K) W]
  [FiniteDimensional (v.adicCompletion K) W]
  (P : (G2CoxeterEigenspacePullbackR29.admissible D)ᵐᵒᵖ →*
    Module.End (v.adicCompletion K) W)
  (xi r : (v.adicCompletion K)ˣ) (hrsq : (r : v.adicCompletion K) ^ 2 = -3)
  (halpha : Units.map j.toMonoidHom alpha ^ (2 * f) =
    Units.map (algebraMap (v.adicCompletion K) M.closure).toMonoidHom (xi ^ (f + 1)))
  (horder : orderOf (automorphism sigma (2 * f) hr) = 2 * f)
  (chi : Irr (fixed sigma (2 * f)))
  (htrace : G2CoxeterLocalUpperR29.TraceRecognition D P xi j chi)

local notation "phi" => automorphism sigma (2 * f) hr

include hj htrace r hrsq halpha horder in
/-- Apply the constructed original local upper, then retain its one character
for all local automorphisms in the actual completion model. -/
theorem original_localReturns
    (hvalues : ∀ Y : Irr (Ambient phi), Y.field ≤ E)
    (hvirtual : CyclotomicVirtualTraceComparisonInputR29.Input (Ambient phi) M.closure j)
    (hA : BrauerRealisationInput (Ambient phi))
    (hN : BrauerRealisationInput (normal phi))
    (hQ : BrauerRealisationInput (Ambient phi ⧸ normal phi)) :
    M.LocalReturns
      (fun Y : CharacterExtensions (normal phi) (normalCharacter phi chi) =>
        value E Y.val (hvalues Y.val))
      (unit E alpha halphaE : E)
      (CyclicKummerCharacterEquations.exponent (normal phi) (generator phi) (generator_spans phi)) := by
  obtain ⟨Y, hY⟩ := G2CoxeterLocalUpperR29.exists_local_extension
    D P xi r hrsq j alpha halpha horder chi htrace hvirtual hA hN hQ
  exact localReturns_of_return E K M hE j hj (normal phi) (normalCharacter phi chi)
    hvalues (generator phi) (generator_spans phi) alpha halphaE hA Y
    (G2CoxeterLocalUpperR29.localLine xi j alpha halpha horder)
    (G2CoxeterLocalUpperR29.localLine_generator xi j alpha halpha horder) hY

end Feit.G2CoxeterLocalModelR29
