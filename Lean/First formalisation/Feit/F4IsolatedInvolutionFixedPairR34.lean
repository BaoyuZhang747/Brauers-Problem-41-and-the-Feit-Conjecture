import Feit.G2SplitOriginalFixedPairR31

/-! Original fixed-pair application for the four isolated involution HC
series of F4 in odd characteristic. The same source, normalized Hecke
parameters and induced constituent are retained. An arbitrary complex
cyclic extension is constructed; rational cyclic extendibility is not assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4IsolatedInvolutionFixedPairR34
open Representation CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterConnectedCentreFixedPairR28 CarterOriginalNormalizedHeckeInputR28
open HeckePrescribedSplittingInputR28
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftInflatedSourceR14 (lowerAction)

/-- The four actual relative types have rank two or four and no six-edge. -/
private theorem small_relative_rational_conditions {T : Type*} [Fintype T]
    (M : CoxeterMatrix T) (hcard : Fintype.card T = 2 ∨ Fintype.card T = 4)
    (hno6 : ∀ i j : T, M i j ≠ 6) (a : T → ℕ) :
    NoExceptionalComponents M ∧ G2ParameterParity M a := by
  have hc : Fintype.card T ≤ 4 := by rcases hcard with h | h <;> omega
  constructor
  · constructor
    · rintro ⟨e, _⟩
      have he := Fintype.card_le_of_injective e e.injective
      simp only [Fintype.card_fin] at he
      omega
    · rintro ⟨e, _⟩
      have he := Fintype.card_le_of_injective e e.injective
      simp only [Fintype.card_fin] at he
      omega
  · intro e he
    have hm := he.1 0 1
    norm_num [CoxeterMatrix.G₂] at hm
    exact (hno6 (e 0) (e 1) hm).elim

/-- Finite center and outer disjointness use the same faithful field action. -/
private theorem faithful_geometry {G : Type*} [Group G] [Fintype G]
    (phi : MulAut G) (hfaith : Function.Injective (CyclicLiftSourceTransportR14.action phi)) :
    Subgroup.center G = ⊥ ∧
      Subgroup.zpowers phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥ := by
  constructor
  · apply le_antisymm ?_ bot_le
    intro g hg
    apply Subgroup.mem_bot.mpr
    have hc : MulAut.conj g = (1 : MulAut G) := by
      apply MulEquiv.ext
      intro x
      change g * x * g⁻¹ = x
      rw [← Subgroup.mem_center_iff.mp hg x, mul_inv_cancel_right]
    have he : CyclicLiftSourceTransportR14.action phi (SemidirectProduct.inl g) =
        CyclicLiftSourceTransportR14.action phi 1 := by
      rw [CyclicLiftSourceTransportR14.action_inl, hc, map_one]
    exact congrArg (fun z : Ambient phi => z.left) (hfaith he)
  · apply le_antisymm ?_ bot_le
    intro a ha
    apply Subgroup.mem_bot.mpr
    obtain ⟨g, hg⟩ := ha.2
    let t : Subgroup.zpowers phi := ⟨a, ha.1⟩
    have ht : CyclicLiftSourceTransportR14.action phi (SemidirectProduct.inr t) = a := by
      apply MulEquiv.ext
      intro x
      rw [CyclicLiftSourceTransportR14.action_apply]
      change 1 * a x * 1⁻¹ = a x
      simp
    have he : CyclicLiftSourceTransportR14.action phi (SemidirectProduct.inr t) =
        CyclicLiftSourceTransportR14.action phi (SemidirectProduct.inl g) := by
      rw [ht, CyclicLiftSourceTransportR14.action_inl]
      exact hg.symm
    exact congrArg (fun z : Ambient phi => (z.right : MulAut G)) (hfaith he)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p) (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p) (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin)
  (hfaith : Function.Injective (CyclicLiftSourceTransportR14.action F.phi))
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (hsourceRat : characterField rho.character = ⊥)
  (hsourceFixed : ∀ l : C.levi J,
    rho.character (lowerAction F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _) l) =
      rho.character l)
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) J rho)
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic b J) 1))

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "root" => hroot hstruct
local notation "longest" => allBaseChoices C
local notation "R" => CarterOriginalCommutantInterfaceR25.action C (geo) J hJ rho
local notation "Z" => standardInflated C (geo) J hJ rho
local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C (hBN) (root) (hg) (longest) J rho T hT hlin

include hconnected hproduct htwo hunramified hequal hG1 hG2 hfaith hirr hcusp
  hsourceRat hsourceFixed hAmbient hHP in
/-- Each of the four original HC series gives its rational matched relation. -/
theorem exists_original_involution_fixed_pair
    (hcard : Fintype.card T = 2 ∨ Fintype.card T = 4)
    (hno6 : ∀ i j : T, M i j ≠ 6)
    (A : T → IntertwiningMap R R) (param : T → ℚ)
    (hfamily : NormalizedSupportedFamily C (hBN) (root) (hg) (longest)
      J hJ rho T hT hlin A param)
    {W0 : Type*} [Group W0] (cs : CoxeterSystem M W0) (a : T → ℕ)
    (hscope : WeylParameterScope cs (Fintype.card k) a param)
    (hsplit : PrescribedSplittingInput cs (Fintype.card k) a param)
    (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)
    (Phi : CoxeterHeckePresentationR2.Algebra ℂ M
      (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (param i : (⊥ : IntermediateField ℚ ℂ))) ≃ₐ[ℂ] IntertwiningMap R R)
    (hgenerator : ∀ i : T, Phi (CoxeterHeckePresentationR2.generator ℂ M
      (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (param i : (⊥ : IntermediateField ℚ ℂ))) i) = A i)
    (chi : Irr G)
    (hocc : characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b J)) (Z)).character
      (chi : G → ℂ) ≠ 0) :
    chi.field = ⊥ ∧
      ∃ Q : CyclotomicMatchedPairRealization G chi.realization
          (CyclicLiftSourceTransportR14.action F.phi).range,
        Q.pair.alpha.field = ⊥ := by
  classical
  letI : IsIrreducible rho := hirr
  obtain ⟨Xi, hext⟩ := CyclicLiftInvariantExtensionR31.exists_representation
    F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
    (orderOf F.phi) rfl (map_one F.phi)
    (by simpa only [one_pow] using (C.levi J).one_mem) rho hirr hsourceFixed
  have hind : (Representation.ind (Subgroup.subtype (C.parabolic b J)) (Z)).character =
      (R).character := Representation.char_iso
        (FiniteIndexInductionEquiv.equiv (C.parabolic b J) (Z))
  have hoc : characterInnerProduct (chi : G → ℂ) (R).character ≠ 0 := by
    rw [characterInnerProduct_comm, ← hind]
    exact hocc
  have hfield := (CarterOriginalPrescribedConstituentFieldR28.rational_field_conclusion
    C (hBN) (hproduct hstruct) (root) (hg) pin (longest) J hJ rho T hT hlin
    A param hfamily cs a hscope hsplit fieldInput
    (Or.inr (small_relative_rational_conditions (M) hcard hno6 a))
    Phi hgenerator chi hoc).2
  have hRat : chi.field = ⊥ := by
    apply le_antisymm ?_ bot_le
    simpa only [hsourceRat] using hfield
  obtain ⟨Xhat, U, hX, hinv, hU, hmultiple, hreturn, hmatched⟩ :=
    CarterConnectedCentreFixedPairR28.fixed_pair C hstruct hroot hlevi hconnected
      hproduct htwo hunramified hequal hG1 hG2 F J hJ rho hirr hcusp Xi hext
      hAmbient hHP chi hocc
  letI : Nonempty T := Fintype.card_pos_iff.mp (by rcases hcard with h | h <;> omega)
  let i : T := Classical.choice inferInstance
  have hp := CarterGammaCanonicalReflectionR17.chosen_pair
    C (hBN) (root) (hg) (longest) J rho i (hT i i.property)
  have hn := CarterGammaAlternatingNormalFormsR17.simpleReflection_ne_one
    C (hBN) (root) (hg) (longest) J rho T hT i
  have hproper := F4MiddleLeviFixedPairGeometryR31.parabolic_lt_top_of_pairStabilizes
    C (hBN) (hproduct hstruct) (root) (geo) pin J hJ rho _ hp hn
  obtain ⟨hcenter, houter⟩ := faithful_geometry F.phi hfaith
  have hsourceField : (sourceCharacter C J rho hirr).field = characterField rho.character :=
    Irr.field_ofOrdinary _
  obtain ⟨Q0, hAlpha, hUpper, hLower⟩ := hmatched houter hcenter hproper
    (by rw [hsourceField]; exact hfield)
  let Q : CyclotomicMatchedPairRealization G chi.realization
      (CyclicLiftSourceTransportR14.action F.phi).range := {
    ambient := Ambient F.phi
    normal := normal F.phi
    lower := carrier F.phi (C.parabolic b J) 1
    normalEquiv := (normalEquiv F.phi).symm
    actionGroup := conjugationImage (normal F.phi)
    pair := Q0
    action_image := by rw [← MonoidHom.range_comp]; rfl }
  refine ⟨hRat, Q, ?_⟩
  change Q0.alpha.field = ⊥
  rw [hAlpha, CarterOriginalNormalSourceCharacterR25.normalCharacter_field,
    hsourceRat]

end Feit.F4IsolatedInvolutionFixedPairR34
