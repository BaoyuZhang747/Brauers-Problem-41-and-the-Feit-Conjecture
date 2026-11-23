import Feit.F4IsolatedInvolutionFixedPairR34

/-! The original F4 involution HC occurrence from HC-compatible centralizer
labels and Jordan/Harish-Chandra compatibility. B4 has 20 principal and
5 rank-two cuspidal labels; C3 A1 has 20 principal and 4 rank-two cuspidal
labels. The centralizer HC multiplicity is the dimension of its actual
relative-Weyl label, whose positivity is native. The retained fixed-pair
endpoint then applies to the unchanged original chi. No original induced
occurrence, rational cyclic extension or matched relation is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4InvolutionOriginalHCSourceR44
open Representation CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterConnectedCentreFixedPairR28 CarterOriginalNormalizedHeckeInputR28
open HeckePrescribedSplittingInputR28
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftInflatedSourceR14 (lowerAction)


inductive InvolutionClass where
  | b4
  | c3a1

def CuspidalLabels : InvolutionClass → Type
  | .b4 => Fin 5
  | .c3a1 => Fin 4

def Labels (c : InvolutionClass) : Type := Fin 20 ⊕ CuspidalLabels c

def support (c : InvolutionClass) : Labels c → Bool
  | .inl _ => false
  | .inr _ => true

/-- Full HC-compatible Jordan labels give 25 and 24 characters, respectively. -/
theorem original_series_card {S : Type} [Group S] (c : InvolutionClass)
    (series : Set (Irr S)) (jordan : Labels c ≃ series) :
    Nat.card series = match c with | .b4 => 25 | .c3a1 => 24 := by
  rw [← Nat.card_congr jordan]
  cases c <;> simp [Labels,CuspidalLabels]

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
theorem original_involution_hc_relation_from_series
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
    (cls : InvolutionClass) (hc : Bool)
    {Uchar Wchar Ddual : Type*} [Group Uchar] [Fintype Uchar] [Group Wchar] [Group Ddual]
    (s : Ddual) (series : Ddual → Set (Irr G))
    (jordan : Labels cls ≃ series s) (unipotent : Labels cls → Irr Uchar)
    (centralInduction : Uchar → ℂ)
    (weylCharacter : {j : Labels cls // support cls j = hc} → Irr Wchar)
    (hscalar : ∀ j, characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b J)) (Z)).character
        ((jordan j).val : G → ℂ) =
      characterInnerProduct centralInduction (unipotent j : Uchar → ℂ))
    (hcentral : ∀ j (hj : support cls j = hc),
      characterInnerProduct centralInduction (unipotent j : Uchar → ℂ) =
        ((weylCharacter ⟨j,hj⟩).degree : ℂ))
    (hchi : chi ∈ series s)
    (hselected : support cls (jordan.symm ⟨chi,hchi⟩) = hc) :
    chi.field = ⊥ ∧
      ∃ Q : CyclotomicMatchedPairRealization G chi.realization
          (CyclicLiftSourceTransportR14.action F.phi).range,
        Q.pair.alpha.field = ⊥ := by
  let j := jordan.symm ⟨chi,hchi⟩
  have he : (jordan j).val = chi :=
    congrArg Subtype.val (jordan.apply_symm_apply ⟨chi,hchi⟩)
  have hv := hscalar j
  rw [he,hcentral j hselected] at hv
  have hocc : characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b J)) (Z)).character
        (chi : G → ℂ) ≠ 0 := by
    rw [hv]
    exact Nat.cast_ne_zero.mpr (weylCharacter ⟨j,hselected⟩).degree_pos.ne'
  exact F4IsolatedInvolutionFixedPairR34.exists_original_involution_fixed_pair
    C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2
    F hfaith J hJ rho hirr hcusp hsourceRat hsourceFixed T hT hlin hAmbient hHP
    hcard hno6 A param hfamily cs a hscope hsplit fieldInput Phi hgenerator chi hocc

end Feit.F4InvolutionOriginalHCSourceR44
