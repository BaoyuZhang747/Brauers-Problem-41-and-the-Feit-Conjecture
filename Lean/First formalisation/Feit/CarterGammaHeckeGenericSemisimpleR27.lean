import Feit.RegularTraceSemisimplicityR27
import Feit.CarterGammaHeckeBasisR25
import Feit.CoxeterHeckeAtOneR25
import Feit.HeckeScalarExtensionR18
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.RatFunc.Basic

/-! Generic semisimplicity on the SAME original relative Hecke algebra.
Its actual PBW basis supplies finite freeness, and its actual evaluation-at-one
fibre is the group algebra. Neither a basis nor trace nondegeneracy is supplied.
The structural exponents remain explicit. Generic splitting, original q-power
identification and the SAME-v/Tits correspondence remain separate obligations. -/
noncomputable section
open scoped TensorProduct Polynomial
namespace Feit.CarterGammaHeckeGenericSemisimpleR27
open CoxeterHeckePresentationR2 CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterGammaCoxeterSystemR18 CarterGammaCoxeterWordsR18
open InvolutionWordLengthR17 FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open RegularTraceSpecializationR27 RegularTraceSemisimplicityR27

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

include hJ hext hgen in
theorem generic_regularTraceForm_nondegenerate (a : T → ℕ)
    (ha : ∀ i j, ¬Even (M i j) → a i = a j) :
    (regularTraceForm (RatFunc ℂ)
      (CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) M
        (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
          ((Polynomial.X : Polynomial ℂ) ^ a i)))).Nondegenerate := by
  classical
  letI : Fintype W := Fintype.ofFinite _
  let q : T → Polynomial ℂ := fun i => Polynomial.X ^ a i
  have hodd : ∀ i j, ¬Even (M i j) → q i = q j := by
    intro i j hij
    simp only [q, ha i j hij]
  let H := CoxeterHeckePresentationR2.Algebra (Polynomial ℂ) M q
  let bO := CarterGammaHeckeBasisR25.basis C hBN hroot hgeo longest J hJ
    rho T hT hlin hext hgen (Polynomial ℂ) q hodd
  letI : Module.Free (Polynomial ℂ) H := Module.Free.of_basis bO
  letI : Module.Finite (Polynomial ℂ) H := Module.Finite.of_basis bO
  let ε : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom 1
  letI : _root_.Algebra (Polynomial ℂ) ℂ := ε.toAlgebra
  have hq : (fun i => algebraMap (Polynomial ℂ) ℂ (q i)) = (fun _ : T => 1) := by
    funext i
    change ε (q i) = 1
    simp only [ε, q, Polynomial.coe_evalRingHom, Polynomial.eval_X_pow, one_pow]
  let e0 : (ℂ ⊗[Polynomial ℂ] H) ≃ₐ[ℂ] MonoidAlgebra ℂ W := by
    have e := HeckeScalarExtensionR18.scalarExtension (Polynomial ℂ) ℂ M q
    rw [hq] at e
    exact e.trans (CoxeterHeckeAtOneR25.equiv ℂ (cs))
  have hG := group_regularTraceForm_nondegenerate ℂ W
  have hspecial : (regularTraceForm ℂ (ℂ ⊗[Polynomial ℂ] H)).Nondegenerate := by
    constructor
    · intro x hx
      apply e0.injective
      rw [map_zero]
      apply hG.1 (e0 x)
      intro y
      obtain ⟨z, rfl⟩ := e0.surjective y
      rw [regularTraceForm_algEquiv]
      exact hx z
    · intro y hy
      apply e0.injective
      rw [map_zero]
      apply hG.2 (e0 y)
      intro x
      obtain ⟨z, rfl⟩ := e0.surjective x
      rw [regularTraceForm_algEquiv]
      exact hy z
  have hgeneric := nondegenerate_fraction_of_specialization
    (Polynomial ℂ) H ℂ (RatFunc ℂ) hspecial
  let eK := HeckeScalarExtensionR18.scalarExtension
    (Polynomial ℂ) (RatFunc ℂ) M q
  constructor
  · intro x hx
    apply eK.symm.injective
    rw [map_zero]
    apply hgeneric.1 (eK.symm x)
    intro y
    have h := regularTraceForm_algEquiv (RatFunc ℂ) _ eK (eK.symm x) y
    rw [eK.apply_symm_apply] at h
    exact h.symm.trans (hx (eK y))
  · intro y hy
    apply eK.symm.injective
    rw [map_zero]
    apply hgeneric.2 (eK.symm y)
    intro x
    have h := regularTraceForm_algEquiv (RatFunc ℂ) _ eK x (eK.symm y)
    rw [eK.apply_symm_apply] at h
    exact h.symm.trans (hy (eK x))

include hJ hext hgen in
theorem generic_isSemisimple (a : T → ℕ)
    (ha : ∀ i j, ¬Even (M i j) → a i = a j) :
    IsSemisimpleRing (CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) M
      (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
        ((Polynomial.X : Polynomial ℂ) ^ a i))) := by
  classical
  letI : Fintype W := Fintype.ofFinite _
  let q : T → RatFunc ℂ := fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
    ((Polynomial.X : Polynomial ℂ) ^ a i)
  have hodd : ∀ i j, ¬Even (M i j) → q i = q j := by
    intro i j hij
    simp only [q, ha i j hij]
  let bK := CarterGammaHeckeBasisR25.basis C hBN hroot hgeo longest J hJ
    rho T hT hlin hext hgen (RatFunc ℂ) q hodd
  letI : Module.Finite (RatFunc ℂ)
      (CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) M q) := Module.Finite.of_basis bK
  exact isSemisimple_of_regularTraceForm (RatFunc ℂ) _
    (generic_regularTraceForm_nondegenerate C hBN hroot hgeo longest J hJ
      rho T hT hlin hext hgen a ha)

end Feit.CarterGammaHeckeGenericSemisimpleR27
