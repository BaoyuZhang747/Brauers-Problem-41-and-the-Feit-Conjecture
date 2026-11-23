import Feit.CarterGammaHeckeIntegralMatricesR25
import Feit.CoxeterHeckeAtOneR25
import Feit.QuadraticMatrixSpecializationCountR25
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RepresentationTheory.Character

/-! Parameter-one specialization of the SAME derived integral Hecke matrices.
The polynomial PID, fraction field, evaluation map and residue representation
are constructed. The residue need not be irreducible: original wall exponents,
the generic simple and the manuscript's SAME-v/Tits attachment remain separate. -/
noncomputable section
namespace Feit.CarterGammaHeckePolynomialSpecializationR25
open scoped Polynomial
open CoxeterHeckePresentationR2

section Residue
variable {B W : Type*} [Group W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (a : B → ℕ) (n : ℕ)
  (A : CoxeterHeckePresentationR2.Algebra (Polynomial ℂ) M
    (fun i => (Polynomial.X : Polynomial ℂ) ^ a i) →ₐ[Polynomial ℂ]
      Matrix (Fin n) (Fin n) (Polynomial ℂ))

/-- One residue representation and its literal generator determinant counts. -/
theorem exists_residue_representation :
    ∃ Rbar : Representation ℂ W (Fin n → ℂ),
      (∀ i, Rbar (cs.simple i) = Matrix.toLinAlgEquiv'
        ((A (generator (Polynomial ℂ) M
          (fun j => (Polynomial.X : Polynomial ℂ) ^ a j) i)).map
            (Polynomial.evalRingHom (1 : ℂ)))) ∧
      ∀ i, ∃ c ≤ n,
        (A (generator (Polynomial ℂ) M
          (fun j => (Polynomial.X : Polynomial ℂ) ^ a j) i)).det =
            (-1 : Polynomial ℂ) ^ (n - c) * ((Polynomial.X : Polynomial ℂ) ^ a i) ^ c ∧
        (2 : ℂ) * (c : ℂ) = (n : ℂ) + Rbar.character (cs.simple i) := by
  classical
  let q : B → Polynomial ℂ := fun i => Polynomial.X ^ a i
  let ε : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom 1
  let F : Matrix (Fin n) (Fin n) (Polynomial ℂ) →+* Matrix (Fin n) (Fin n) ℂ :=
    ε.mapMatrix
  let P : B → Matrix (Fin n) (Fin n) ℂ :=
    fun i => F (A (generator (Polynomial ℂ) M q i))
  have hε (i : B) : ε (q i) = 1 := by
    simp only [ε, q, Polynomial.coe_evalRingHom, Polynomial.eval_X_pow, one_pow]
  have hquad (i : B) :
      (A (generator (Polynomial ℂ) M q i) - q i • 1) *
        (A (generator (Polynomial ℂ) M q i) + 1) = 0 := by
    have hs : A (algebraMap (Polynomial ℂ) _ (q i)) =
        q i • (1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) :=
      (A.commutes (q i)).trans (Algebra.algebraMap_eq_smul_one (q i))
    have h := congrArg A (quadratic (Polynomial ℂ) M q i)
    have hm : (A (generator (Polynomial ℂ) M q i) -
        A (algebraMap (Polynomial ℂ) (CoxeterHeckePresentationR2.Algebra (Polynomial ℂ) M q) (q i))) *
          (A (generator (Polynomial ℂ) M q i) + 1) = 0 := by
      simpa only [map_mul, map_sub, map_add, map_one, map_zero] using h
    exact (congrArg (fun z : Matrix (Fin n) (Fin n) (Polynomial ℂ) =>
      (A (generator (Polynomial ℂ) M q i) - z) *
        (A (generator (Polynomial ℂ) M q i) + 1)) hs.symm).trans hm
  have hscalar (i : B) : F (q i • 1) = 1 := by
    change (q i • (1 : Matrix (Fin n) (Fin n) (Polynomial ℂ))).map ε = 1
    ext j k
    by_cases hjk : j = k <;>
      simp [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hjk, hε]
  have hq1 (i : B) :
      (P i - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) 1) * (P i + 1) = 0 := by
    have h := congrArg F (hquad i)
    simpa only [map_mul, map_sub, map_add, map_one, map_zero, hscalar, P] using h
  have hb (i j : B) :
      word P (CoxeterSystem.braidWord M i j) =
        word P (CoxeterSystem.braidWord M j i) := by
    have h := congrArg (fun x => F (A x)) (braid (Polynomial ℂ) M q i j)
    simpa only [word, map_list_prod, List.map_map, Function.comp_def, P] using h
  let E : CoxeterHeckePresentationR2.Algebra ℂ M (fun _ => 1) →ₐ[ℂ]
      Matrix (Fin n) (Fin n) ℂ := evaluate ℂ M (fun _ => 1) P hq1 hb
  let Rbar : Representation ℂ W (Fin n → ℂ) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ]
      Module.End ℂ (Fin n → ℂ)).toMonoidHom.comp
        (E.toMonoidHom.comp (CoxeterHeckeAtOneR25.groupToHecke ℂ cs))
  have hR (i : B) : Rbar (cs.simple i) = Matrix.toLinAlgEquiv' (P i) := by
    change Matrix.toLinAlgEquiv'
      (E (CoxeterHeckeAtOneR25.groupToHecke ℂ cs (cs.simple i))) = _
    rw [CoxeterHeckeAtOneR25.groupToHecke_simple]
    exact congrArg (fun N : Matrix (Fin n) (Fin n) ℂ => Matrix.toLinAlgEquiv' N)
      (evaluate_generator ℂ M (fun _ => 1) P hq1 hb i)
  have hχ (i : B) : Rbar.character (cs.simple i) = (P i).trace := by
    rw [Representation.character, hR]
    exact Matrix.trace_toLin'_eq (P i)
  refine ⟨Rbar, hR, ?_⟩
  intro i
  obtain ⟨c, hc, hd, ht⟩ := QuadraticMatrixSpecializationCountR25.specialization_count
    (S := ℂ) (A (generator (Polynomial ℂ) M q i)) (q i) (hquad i)
  refine ⟨c, by simpa only [Fintype.card_fin] using hc,
    by simpa only [Fintype.card_fin] using hd, ?_⟩
  have htrace : ((A (generator (Polynomial ℂ) M q i)).map ε).trace =
      (P i).trace := rfl
  have hct : (2 : ℂ) * (c : ℂ) = (n : ℂ) +
      ((A (generator (Polynomial ℂ) M q i)).map ε).trace := by
    simpa only [Fintype.card_fin] using ht ε (hε i)
  exact hct.trans (congrArg (fun z : ℂ => (n : ℂ) + z)
    (htrace.trans (hχ i).symm))

end Residue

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
  (a : T → ℕ)
  (ha : ∀ i j, ¬Even ((CarterGammaCoxeterPresentationR17.matrix
    C hBN hroot hgeo longest J rho T hT hlin) i j) → a i = a j)
  {V : Type*} [AddCommGroup V] [Module (RatFunc ℂ) V]
  [FiniteDimensional (RatFunc ℂ) V]
  (rhoGeneric : CoxeterHeckePresentationR2.Algebra (RatFunc ℂ)
    (CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin)
    (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
      ((Polynomial.X : Polynomial ℂ) ^ a i)) →ₐ[RatFunc ℂ] Module.End (RatFunc ℂ) V)

local notation "M" => CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin
local notation "W" => generated (simple C hBN hroot hgeo longest J rho T hT)
local notation "cs" => system C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
local notation "qO" => (fun i : T => (Polynomial.X : Polynomial ℂ) ^ a i)
local notation "HO" => CoxeterHeckePresentationR2.Algebra (Polynomial ℂ) M qO

include ha in
/-- Concrete polynomial specialization, retaining the original generic action. -/
theorem exists_polynomial_specialization :
    letI := Module.restrictScalars (Polynomial ℂ) (RatFunc ℂ) V
    ∃ (L : Submodule (Polynomial ℂ) V) (n : ℕ)
      (bO : Module.Basis (Fin n) (Polynomial ℂ) L)
      (bK : Module.Basis (Fin n) (RatFunc ℂ) V)
      (A : HO →ₐ[Polynomial ℂ] Matrix (Fin n) (Fin n) (Polynomial ℂ))
      (Rbar : Representation ℂ W (Fin n → ℂ)),
      L.FG ∧ Submodule.span (RatFunc ℂ) (L : Set V) = ⊤ ∧
      (∀ i, bK i = (bO i : V)) ∧ n = Module.finrank (RatFunc ℂ) V ∧
      (∀ x : HO, (A x).map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
        LinearMap.toMatrix bK bK
          (rhoGeneric (HeckeScalarExtensionR18.coefficientMap
            (Polynomial ℂ) (RatFunc ℂ) M qO x))) ∧
      (∀ i, Rbar ((cs).simple i) = Matrix.toLinAlgEquiv'
        ((A (generator (Polynomial ℂ) M qO i)).map (Polynomial.evalRingHom (1 : ℂ)))) ∧
      ∀ i, ∃ c ≤ n,
        (A (generator (Polynomial ℂ) M qO i)).det =
          (-1 : Polynomial ℂ) ^ (n - c) * ((Polynomial.X : Polynomial ℂ) ^ a i) ^ c ∧
        (LinearMap.toMatrix bK bK (rhoGeneric (generator (RatFunc ℂ) M
          (fun j => algebraMap (Polynomial ℂ) (RatFunc ℂ) (qO j)) i))).det =
            (-1 : RatFunc ℂ) ^ (n - c) *
              (algebraMap (Polynomial ℂ) (RatFunc ℂ) (qO i)) ^ c ∧
        (2 : ℂ) * (c : ℂ) = (n : ℂ) + Rbar.character ((cs).simple i) := by
  classical
  letI := Module.restrictScalars (Polynomial ℂ) (RatFunc ℂ) V
  have hodd : ∀ i j, ¬Even (M i j) → qO i = qO j := by
    intro i j hij
    exact congrArg (fun e : ℕ => (Polynomial.X : Polynomial ℂ) ^ e) (ha i j hij)
  obtain ⟨L, n, bO, bK, A, hFG, hspan, hb, hn, hA, _hq⟩ :=
    CarterGammaHeckeIntegralMatricesR25.exists_integral_matrices
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
      (Polynomial ℂ) (RatFunc ℂ) qO hodd rhoGeneric
  obtain ⟨Rbar, hR, hcount⟩ := exists_residue_representation (cs) a n A
  refine ⟨L, n, bO, bK, A, Rbar, hFG, hspan, hb, hn, hA, hR, ?_⟩
  intro i
  obtain ⟨c, hc, hd, ht⟩ := hcount i
  refine ⟨c, hc, hd, ?_, ht⟩
  have hm := hA (generator (Polynomial ℂ) M qO i)
  rw [HeckeScalarExtensionR18.coefficientMap_generator] at hm
  calc
    _ = ((A (generator (Polynomial ℂ) M qO i)).map
        (algebraMap (Polynomial ℂ) (RatFunc ℂ))).det := congrArg Matrix.det hm.symm
    _ = algebraMap (Polynomial ℂ) (RatFunc ℂ)
        (A (generator (Polynomial ℂ) M qO i)).det :=
      ((algebraMap (Polynomial ℂ) (RatFunc ℂ)).map_det _).symm
    _ = _ := by rw [hd, map_mul, map_pow, map_neg, map_one, map_pow]

end Feit.CarterGammaHeckePolynomialSpecializationR25
