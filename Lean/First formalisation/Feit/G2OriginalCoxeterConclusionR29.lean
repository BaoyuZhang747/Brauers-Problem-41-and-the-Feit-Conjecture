import Feit.G2OriginalCoxeterMatchedPairR29
import Feit.G2CoxeterOriginalGlobalUpperR29
import Feit.SameRootCyclotomicLineR29

/-! The three original Coxeter cuspidals on the original fixed-point group.
The prescribed character is recognized by the genuine Hc2 trace, for all
compatible embeddings of the entire finite coefficient field. The underlying
variety and geometric pullbacks are independent of the normalization root;
the uniform source family only changes coefficient fields and completions.
The root, upper extension, Lang carrier and common return are constructed.
No extension or coefficient-return conclusion is a source premise. -/
set_option Elab.async false
noncomputable section
namespace Feit.G2OriginalCoxeterConclusionR29
open NumberField IsDedekindDomain EndomorphismFixedPeriodR11
open CyclicAutomorphismAmbient G2CoxeterOriginalGalleryR29
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

universe u

/-- Published cohomology and ordinary trace interpretation, uniformly after
coefficient extension. The source contains no normalized operator or return.
Authentic geometric provenance is an explicit cited interpretation boundary. -/
structure UniformCohomologyInput {X Borels : Type*} [Group X]
    {sigma : X →* X} {f : ℕ} {hr : 0 < 2 * f} [Finite (fixed sigma (2 * f))]
    (D : Geometry (B := Borels) sigma f hr) (xi : (cyclotomicField 3)ˣ)
    (chi : Irr (fixed sigma (2 * f))) where
  models : ∀ (alpha : cyclotomicClosureˣ)
    (v : G2CoxeterOriginalGlobalUpperR29.Places (sigma := sigma) (hr := hr) alpha),
    CyclotomicLocalKummer.LocalModel
      (G2CoxeterOriginalGlobalUpperR29.baseField (sigma := sigma) (hr := hr) alpha)
      (G2CoxeterOriginalGlobalUpperR29.coefficientField (sigma := sigma) (hr := hr) alpha) v
  cohomology : ∀ (alpha : cyclotomicClosureˣ)
    (v : G2CoxeterOriginalGlobalUpperR29.Places (sigma := sigma) (hr := hr) alpha),
    ¬v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) →
      G2CoxeterOriginalGlobalUpperR29.Cohomology.{u} D
        (v.adicCompletion
          (G2CoxeterOriginalGlobalUpperR29.baseField (sigma := sigma) (hr := hr) alpha))
  trace : ∀ alpha : cyclotomicClosureˣ,
    G2CoxeterOriginalGlobalUpperR29.TraceInput D alpha xi chi
      (models alpha) (cohomology alpha)
  virtual : ∀ (alpha : cyclotomicClosureˣ)
    (v : G2CoxeterOriginalGlobalUpperR29.Places (sigma := sigma) (hr := hr) alpha),
    letI : CharZero (models alpha v).closure :=
      charZero_of_injective_ringHom (models alpha v).coefficientEmbedding.injective
    ∀ j : cyclotomicClosure →ₐ[ℚ] (models alpha v).closure,
      CyclotomicVirtualTraceComparisonInputR29.Input
        (Ambient (automorphism sigma (2 * f) hr)) (models alpha v).closure j

theorem original_realization
    (F L : Type) [instF : Field F] [instFinF : Fintype F]
    [instL : Field L] [instAlg : Algebra F L] [instClosed : IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hFinite : FiniteModelSteinbergGeneralR11.FiniteFixedStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
    (recognition : fixed (pointEnd L sigma) 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
    (f : ℕ) (hf : 0 < f)
    [instFinS : Fintype (fixed (pointEnd L sigma) (2 * f))]
    (Borels : Type*)
    (D : Geometry (B := Borels) (pointEnd L sigma) f (Nat.mul_pos (by decide) hf))
    (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition
      (pointEnd L sigma) f (Nat.mul_pos (by decide) hf))
    (hcard : Nat.card (fixed (pointEnd L sigma) (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))
    (xi : (cyclotomicField 3)ˣ)
    (hxi : ((xi : cyclotomicField 3) : ℂ) = -1 ∨
      ((xi : cyclotomicField 3) : ℂ) = (G2FixedSixCharacterR26.zeta3 : ℂ) ∨
      ((xi : cyclotomicField 3) : ℂ) = (G2FixedSixCharacterR26.zeta3 : ℂ) ^ 2)
    (chi : Irr (fixed (pointEnd L sigma) (2 * f)))
    (hchi : chi.field ≤ cyclotomicField 3)
    (U : UniformCohomologyInput.{u} D xi chi)
    (hBA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma)
      (2 * f) (Nat.mul_pos (by decide) hf))))
    (hBN : BrauerRealisationInput (normal (automorphism (pointEnd L sigma)
      (2 * f) (Nat.mul_pos (by decide) hf))))
    (hBQ : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma)
      (2 * f) (Nat.mul_pos (by decide) hf)) ⧸ normal (automorphism (pointEnd L sigma)
      (2 * f) (Nat.mul_pos (by decide) hf))))
    (hBH : ∀ H : Subgroup (Ambient (automorphism (pointEnd L sigma)
      (2 * f) (Nat.mul_pos (by decide) hf))), BrauerRealisationInput H) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) (2 * f))
      chi.realization ⊤) := by
  have hz3 : (G2FixedSixCharacterR26.zeta3 : ℂ) ^ 3 = 1 :=
    G2FixedSixCharacterR26.zeta3_primitive.pow_eq_one
  have hz6 : (G2FixedSixCharacterR26.zeta3 : ℂ) ^ 6 = 1 := by
    calc
      (G2FixedSixCharacterR26.zeta3 : ℂ) ^ 6 =
          ((G2FixedSixCharacterR26.zeta3 : ℂ) ^ 3) ^ 2 := (pow_mul _ 3 2)
      _ = 1 := by rw [hz3, one_pow]
  have hxi6 : ((xi : cyclotomicField 3) : ℂ) ^ 6 = 1 := by
    rcases hxi with hx | hx | hx
    · rw [hx]
      norm_num
    · rw [hx]
      exact hz6
    · rw [hx]
      calc
        ((G2FixedSixCharacterR26.zeta3 : ℂ) ^ 2) ^ 6 =
            ((G2FixedSixCharacterR26.zeta3 : ℂ) ^ 6) ^ 2 := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ = 1 := by rw [hz6, one_pow]
  have hpower6 : (((xi : cyclotomicField 3) : ℂ) ^ (f + 1)) ^ 6 = 1 := by
    calc
      (((xi : cyclotomicField 3) : ℂ) ^ (f + 1)) ^ 6 =
          (((xi : cyclotomicField 3) : ℂ) ^ 6) ^ (f + 1) := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = 1 := by rw [hxi6, one_pow]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
    (((xi : cyclotomicField 3) : ℂ) ^ (f + 1)) (show 0 < 2 * f from Nat.mul_pos (by decide) hf)
  obtain ⟨alpha, halphaz⟩ := SameRootCyclotomicLineR29.exists_same_root_unit z
    (((xi : cyclotomicField 3) : ℂ) ^ (f + 1)) (2 * f) 6
    (Nat.mul_pos (by decide) hf) (by decide) hz hpower6
  have halpha : ((alpha : cyclotomicClosure) : ℂ) ^ (2 * f) =
      ((xi : cyclotomicField 3) : ℂ) ^ (f + 1) := by rw [halphaz]; exact hz
  obtain ⟨Z, hZnormal, hreturns⟩ := G2CoxeterOriginalGlobalUpperR29.exists_returns
    D alpha xi halpha chi A.order (U.models alpha) (U.cohomology alpha)
    hchi (U.trace alpha) (U.virtual alpha) hBA hBN hBQ
  have hcarrier := @G2OriginalCoxeterLowerCarrierR29.exists_original_coxeter_carrier
    F L instF instFinF instL instAlg instClosed G sigma hLang hFinite hDomain recognition
    f hf A.order hcard ((xi : cyclotomicField 3) : ℂ) hxi alpha halpha
  obtain ⟨n, _hn, a, ha, hproperties⟩ := hcarrier
  obtain ⟨Y, ⟨hY, hYalpha⟩, _hunique⟩ := hproperties.2.2.2.2.2
  apply G2OriginalCoxeterMatchedPairR29.matched_of_upper
    (pointEnd L sigma) recognition f hf A n a ha chi Z hZnormal alpha Y hY hYalpha hcard
    hBA (hBH (CyclicNormCarrier.carrier
      (G2OriginalCoxeterLowerCarrierR29.langLower (pointEnd L sigma) recognition f hf n a ha)
      (G2OriginalCoxeterLowerCarrierR29.langElement (pointEnd L sigma) recognition f hf n a ha)))
  intro tau hfix
  let tauK : (IntermediateField.restrict
      G2CoxeterOriginalGlobalUpperR29.sourceFieldInClosure).fixingSubgroup :=
    ⟨tau, (IntermediateField.mem_fixingSubgroup_iff _ tau).mpr
      ((fixesFieldInCyclotomicClosure_iff
        G2CoxeterOriginalGlobalUpperR29.sourceFieldInClosure tau).mp hfix)⟩
  exact hreturns tauK

end Feit.G2OriginalCoxeterConclusionR29
