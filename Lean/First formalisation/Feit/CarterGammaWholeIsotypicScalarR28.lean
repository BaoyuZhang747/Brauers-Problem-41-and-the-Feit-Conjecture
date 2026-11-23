import Feit.CarterGammaPositiveScalarR28
import Feit.CarterOriginalCommutantInterfaceR25
import Feit.IsotypicCharacterProjectorR2

/-! The selected positive Hecke action is the literal postcomposition action
on Hom(chi,R), where R is the original induced representation. Scalarity on
that multiplicity space is transported to the whole canonical chi-projector.
The SAME-label source inputs remain displayed, including their Hom/opposite
interpretation. No opposition norm or source parameter dictionary is assumed
to have been constructed here. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterGammaWholeIsotypicScalarR28
open Representation CoxeterHeckePresentationR2 HeckeSameLabelSpecializationInputR28

section Transport
variable {G U E : Type*} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup E] [Module ℂ E]
  (R : Representation ℂ G E) (chi : Representation ℂ G U)

/-- The canonical action, with no chosen multiplicity-space equivalence. -/
def postcomposition : IntertwiningMap R R →ₐ[ℂ]
    Module.End ℂ (IntertwiningMap chi R) where
  toFun := IntertwiningMap.llcomp chi R R
  map_zero' := by ext f x; rfl
  map_one' := by ext f x; rfl
  map_add' a b := by ext f x; rfl
  map_mul' a b := by ext f x; rfl
  commutes' c := by ext f x; rfl

theorem postcomposition_apply (a : IntertwiningMap R R)
    (f : IntertwiningMap chi R) (x : U) :
    postcomposition R chi a f x = a (f x) := rfl

variable [Fintype G] [FiniteDimensional ℂ U] [FiniteDimensional ℂ E]
  [IsIrreducible chi]

/-- A scalar on the literal Hom action is the same scalar on the entire
canonical isotypic image; no primitive or decomposition is supplied. -/
theorem scalar_on_projector (a : IntertwiningMap R R) (c : ℂ)
    (hscalar : postcomposition R chi a = c • 1) :
    ∀ x ∈ LinearMap.range (IsotypicCharacterProjectorR2.operator chi R),
      a x = c • x := by
  let aM : Module.End (MonoidAlgebra ℂ G) R.asModule :=
    IntertwiningMap.equivLinearMapAsModule R R a
  have hsub : isotypicComponent (MonoidAlgebra ℂ G) R.asModule chi.asModule ≤
      LinearMap.eqLocus aM (c • 1) := by
    apply sSup_le
    rintro m ⟨e⟩ x hx
    let f : IntertwiningMap chi R :=
      (IntertwiningMap.equivLinearMapAsModule chi R).symm
        (m.subtype.comp e.symm.toLinearMap)
    let u : U := chi.asModuleEquiv (e ⟨x, hx⟩)
    have hfx : f u = R.asModuleEquiv x := by
      change R.asModuleEquiv (m.subtype (e.symm (e ⟨x, hx⟩))) = R.asModuleEquiv x
      rw [e.symm_apply_apply]
      rfl
    have hv := congrArg (fun g : IntertwiningMap chi R => g u)
      (LinearMap.congr_fun hscalar f)
    change a (f u) = c • f u at hv
    rw [hfx] at hv
    change aM x = (c • (1 : Module.End (MonoidAlgebra ℂ G) R.asModule)) x
    apply R.asModuleEquiv.injective
    exact hv
  intro x hx
  have hm : R.asModuleEquiv.symm x ∈
      isotypicComponent (MonoidAlgebra ℂ G) R.asModule chi.asModule := by
    rw [← IsotypicCharacterProjectorR2.range_moduleOperator chi R]
    obtain ⟨y, hy⟩ := hx
    refine ⟨R.asModuleEquiv.symm y, ?_⟩
    apply R.asModuleEquiv.injective
    exact hy
  have hv := hsub hm
  change aM (R.asModuleEquiv.symm x) =
    (c • (1 : Module.End (MonoidAlgebra ℂ G) R.asModule)) (R.asModuleEquiv.symm x) at hv
  exact congrArg R.asModuleEquiv hv
end Transport

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterGammaCoxeterSystemR18 CarterGammaCoxeterWordsR18
open InvolutionWordLengthR17 FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
  (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
  (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)

local notation "M" => CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin
local notation "W" => generated (simple C hBN hroot hgeo longest J rho T hT)
local notation "cs" => system C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
local notation "R" => CarterOriginalCommutantInterfaceR25.action C
  (CarterOffGammaRawReverseR15.standardGeometry C hgeo) J hJ rho

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℂ) V]
  [FiniteDimensional (RatFunc ℂ) V] [Nontrivial V]
  {B : Type*} [Ring B] [Algebra (RatFunc ℂ) B]

/-- The longest-square scalar on every copy of the prescribed original chi.
The actual generator equality makes the output a word in the chosen original
endomorphisms, not a new arbitrary representation of the same dimension. -/
theorem exists_whole_isotypic_scalar (a : T → ℕ)
    (ha : ∀ i j, ¬Even (M i j) → a i = a j) (q r : ℝ)
    (Phi : CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) M
      (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
        ((Polynomial.X : Polynomial ℂ) ^ (2 * a i))) ≃ₐ[RatFunc ℂ]
          (Module.End (RatFunc ℂ) V × B))
    (Psi : CoxeterHeckePresentationR2.Algebra ℂ M (fun i => (q : ℂ) ^ a i) →ₐ[ℂ]
      IntertwiningMap R R)
    (A : T → IntertwiningMap R R)
    (hPsi : ∀ i, Psi (generator ℂ M (fun j => (q : ℂ) ^ a j) i) = A i)
    (chi : OrdinaryIrreducibleCharacter G) (v : OrdinaryIrreducibleCharacter W)
    (hScope : SourceScope (cs) a q r)
    (hOne : AtOneLabelInput a Phi (cs) v)
    (hPositive : AtPositiveLabelInput (E := IntertwiningMap chi.representation R) a Phi q r
      ((postcomposition R chi.representation).comp Psi)) :
    letI : Fintype W := Fintype.ofFinite _
    ∃ (l : List T) (weight : W → ℕ) (c : ℤ) (m : ℕ),
      (cs).IsReduced l ∧ (∀ w : W, (cs).length w ≤ l.length) ∧
      (∀ i, weight ((cs).simple i) = a i) ∧
      (∀ w t, weight (w * t * w⁻¹) = weight t) ∧
      (∀ t, ¬(cs).IsReflection t → weight t = 0) ∧
      (c : ℂ) = WeightedInvolutionCharacterScalarR24.scalar
        (fun t => (weight t : ℤ)) v ∧
      (m : ℤ) = (∑ t ∈ Finset.univ.filter (cs).IsReflection, (weight t : ℤ)) + c ∧
      ∀ x ∈ LinearMap.range (IsotypicCharacterProjectorR2.operator chi.representation R),
        ((word (fun i => (A i).toLinearMap) l) ^ 2) x =
          (q : ℂ) ^ ((∑ t ∈ Finset.univ.filter (cs).IsReflection, (weight t : ℤ)) + c) • x := by
  classical
  letI : Fintype W := Fintype.ofFinite _
  obtain ⟨l, weight, c, m, hred, hmax, hw, hc, hz, hcval, hm, hscalar⟩ :=
    CarterGammaPositiveScalarR28.exists_positive_scalar
      (V := V) (B := B) (E := IntertwiningMap chi.representation R)
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
      a ha q r Phi ((postcomposition R chi.representation).comp Psi) v hScope hOne hPositive
  have hword : Psi (word (generator ℂ M (fun j => (q : ℂ) ^ a j)) l) = word A l := by
    simp only [word, map_list_prod, List.map_map, Function.comp_def, hPsi]
  change postcomposition R chi.representation
    (Psi (word (generator ℂ M (fun j => (q : ℂ) ^ a j)) l ^ 2)) = _ at hscalar
  rw [map_pow, hword] at hscalar
  refine ⟨l, weight, c, m, hred, hmax, hw, hc, hz, hcval, hm, ?_⟩
  intro x hx
  letI : IsIrreducible chi.representation := chi.irreducible
  have hv := scalar_on_projector R chi.representation ((word A l) ^ 2) _ hscalar x hx
  have hmap : ((word A l) ^ 2).toLinearMap = (word (fun i => (A i).toLinearMap) l) ^ 2 := by
    let forget : IntertwiningMap R R →* Module.End ℂ
        (CarterOriginalCommutantInterfaceR25.carrier C
          (CarterOffGammaRawReverseR15.standardGeometry C hgeo) J hJ rho) :=
      { toFun := fun f => f.toLinearMap
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    change forget ((word A l) ^ 2) = _
    simp only [map_pow, word, map_list_prod, List.map_map, Function.comp_def]
    rfl
  rw [← hmap]
  exact hv

end Feit.CarterGammaWholeIsotypicScalarR28
