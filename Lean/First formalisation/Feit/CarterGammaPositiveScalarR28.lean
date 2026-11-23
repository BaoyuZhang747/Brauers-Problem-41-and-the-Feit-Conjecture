import Feit.CarterGammaDoubledExponentR28
import Feit.HeckeSameLabelSpecializationInputR28

/-! The manuscript's positive longest-square scalar, derived on the SAME
selected positive simple action from precise independent specialization
inputs. Square-root parameters, the original relative Coxeter system and the
integer exponent are retained. The original parameter dictionary, Hom/action
attachment, full isotypic transport and opposition norm remain separate. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterGammaPositiveScalarR28
open CoxeterHeckePresentationR2 HeckeSameLabelSpecializationInputR28
open CarterGammaLongestSplitScalarR27

private theorem positive_word_square {S E : Type*} [AddCommGroup E] [Module ℂ E]
    {M : CoxeterMatrix S} (a : S → ℕ) (q r : ℝ) {n : ℕ}
    (A : PolynomialFamily (M := M) a →ₐ[Polynomial ℂ]
      Matrix (Fin n) (Fin n) (Polynomial ℂ))
    (tau : PositiveFamily (M := M) a q →ₐ[ℂ] Module.End ℂ E)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] E)
    (he : ∀ i z, e (Matrix.toLinAlgEquiv'
      ((A (generator (Polynomial ℂ) M
        (fun j => (Polynomial.X : Polynomial ℂ) ^ (2 * a j)) i)).map
          (Polynomial.evalRingHom (r : ℂ))) z) =
        tau (generator ℂ M (fun j => (q : ℂ) ^ a j) i) (e z))
    (l : List S) (k : ℕ)
    (hpoly : A (word (generator (Polynomial ℂ) M
      (fun j => (Polynomial.X : Polynomial ℂ) ^ (2 * a j))) l ^ 2) =
        algebraMap (Polynomial ℂ) (Matrix (Fin n) (Fin n) (Polynomial ℂ))
          ((Polynomial.X : Polynomial ℂ) ^ k)) :
    tau (word (generator ℂ M (fun j => (q : ℂ) ^ a j)) l ^ 2) =
      (r : ℂ) ^ k • 1 := by
  let eps := Polynomial.evalRingHom (r : ℂ)
  let F : PolynomialFamily (M := M) a →* Module.End ℂ E :=
    (e.conjAlgEquiv ℂ).toMonoidHom.comp
      ((Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ]
        Module.End ℂ (Fin n → ℂ)).toMonoidHom.comp
          (eps.mapMatrix.toMonoidHom.comp A.toMonoidHom))
  have hgen (i : S) : F (generator (Polynomial ℂ) M
      (fun j => (Polynomial.X : Polynomial ℂ) ^ (2 * a j)) i) =
        tau (generator ℂ M (fun j => (q : ℂ) ^ a j) i) := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := e.surjective x
    change e (Matrix.toLinAlgEquiv'
      ((A (generator (Polynomial ℂ) M
        (fun j => (Polynomial.X : Polynomial ℂ) ^ (2 * a j)) i)).map eps)
          (e.symm (e z))) = _
    rw [e.symm_apply_apply]
    exact he i z
  let Delta := word (generator (Polynomial ℂ) M
    (fun j => (Polynomial.X : Polynomial ℂ) ^ (2 * a j))) l
  have hword : F Delta = tau (word (generator ℂ M (fun j => (q : ℂ) ^ a j)) l) := by
    simp only [Delta, word, map_list_prod, List.map_map, Function.comp_def, hgen]
  have hmatrix : (A (Delta ^ 2)).map eps = (r : ℂ) ^ k • 1 := by
    rw [hpoly]
    ext i j
    simp only [Matrix.map_apply, Matrix.algebraMap_matrix_apply]
    by_cases hij : i = j <;>
      simp [Matrix.smul_apply, Matrix.one_apply, hij, smul_eq_mul, eps]
  have hF : F (Delta ^ 2) = (r : ℂ) ^ k • 1 := by
    change e.conjAlgEquiv ℂ (Matrix.toLinAlgEquiv' ((A (Delta ^ 2)).map eps)) = _
    rw [hmatrix, map_smul, map_one, map_smul, map_one]
  have ht : F (Delta ^ 2) =
      tau (word (generator ℂ M (fun j => (q : ℂ) ^ a j)) l ^ 2) := by
    rw [map_pow, hword, map_pow]
  exact ht.symm.trans hF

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

variable {V E : Type*} [AddCommGroup V] [Module (RatFunc ℂ) V]
  [FiniteDimensional (RatFunc ℂ) V] [Nontrivial V]
  [AddCommGroup E] [Module ℂ E]
  {B : Type*} [Ring B] [Algebra (RatFunc ℂ) B]

/-- The positive scalar uses the prescribed label and action, with the exact
cited source scope displayed. The exponent is an integer, not an assumed Nat. -/
theorem exists_positive_scalar (a : T → ℕ)
    (ha : ∀ i j, ¬Even (M i j) → a i = a j) (q r : ℝ)
    (Phi : CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) M
      (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
        ((Polynomial.X : Polynomial ℂ) ^ (2 * a i))) ≃ₐ[RatFunc ℂ]
          (Module.End (RatFunc ℂ) V × B))
    (tau : CoxeterHeckePresentationR2.Algebra ℂ M (fun i => (q : ℂ) ^ a i) →ₐ[ℂ]
      Module.End ℂ E)
    (v : OrdinaryIrreducibleCharacter W)
    (hScope : SourceScope (cs) a q r)
    (hOne : AtOneLabelInput a Phi (cs) v)
    (hPositive : AtPositiveLabelInput a Phi q r tau) :
    letI : Fintype W := Fintype.ofFinite _
    ∃ (l : List T) (weight : W → ℕ) (c : ℤ) (m : ℕ),
      (cs).IsReduced l ∧ (∀ w : W, (cs).length w ≤ l.length) ∧
      (∀ i, weight ((cs).simple i) = a i) ∧
      (∀ w t, weight (w * t * w⁻¹) = weight t) ∧
      (∀ t, ¬(cs).IsReflection t → weight t = 0) ∧
      (c : ℂ) = WeightedInvolutionCharacterScalarR24.scalar
        (fun t => (weight t : ℤ)) v ∧
      (m : ℤ) = (∑ t ∈ Finset.univ.filter (cs).IsReflection, (weight t : ℤ)) + c ∧
      tau (word (generator ℂ M (fun j => (q : ℂ) ^ a j)) l ^ 2) =
        (q : ℂ) ^ ((∑ t ∈ Finset.univ.filter (cs).IsReflection, (weight t : ℤ)) + c) • 1 := by
  classical
  letI : Fintype W := Fintype.ofFinite _
  obtain ⟨l, hred, hmax, hdata⟩ := CarterGammaDoubledExponentR28.exists_doubled_exponent
    (V := V) (B := B) C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
  obtain ⟨n, bK, A, Rbar, weight, k, hn, hA, hR, hw, hc, hz, hs, hocc⟩ := hdata a ha Phi
  obtain ⟨f, hf⟩ := hOne n bK A hA Rbar hR
  obtain ⟨c, m, hcval, hm, hk⟩ := hocc v f hf
  obtain ⟨e, he⟩ := hPositive n bK A hA
  let qO : T → Polynomial ℂ := fun i => Polynomial.X ^ (2 * a i)
  let Delta := word (generator (Polynomial ℂ) M qO) l
  have hcoeff :
      HeckeScalarExtensionR18.coefficientMap (Polynomial ℂ) (RatFunc ℂ) M qO (Delta ^ 2) =
        word (generator (RatFunc ℂ) M
          (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ) (qO i))) l ^ 2 := by
    simp only [Delta, word, map_pow, map_list_prod, List.map_map, Function.comp_def,
      HeckeScalarExtensionR18.coefficientMap_generator]
  have hscalar : (A (Delta ^ 2)).map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X : Polynomial ℂ)) ^ k • 1 := by
    rw [hA, hcoeff, hs, map_smul, LinearMap.toMatrix_one]
  have hpoly : A (Delta ^ 2) =
      algebraMap (Polynomial ℂ) (Matrix (Fin n) (Fin n) (Polynomial ℂ))
        ((Polynomial.X : Polynomial ℂ) ^ k) := by
    apply Matrix.ext
    intro i j
    apply RatFunc.algebraMap_injective ℂ
    have hv := congrArg (fun mat : Matrix (Fin n) (Fin n) (RatFunc ℂ) => mat i j) hscalar
    by_cases hij : i = j <;>
      simpa [Matrix.map_apply, Matrix.smul_apply, Matrix.algebraMap_matrix_apply,
        Matrix.one_apply, hij, smul_eq_mul] using hv
  have hpos := positive_word_square a q r A tau e he l k hpoly
  obtain ⟨_hfinite, _hapos, _hconj, _hq, _hr, hrsq, _hsplit⟩ := hScope
  have hrsqC : (r : ℂ) ^ 2 = (q : ℂ) := by exact_mod_cast hrsq
  have hpower : (r : ℂ) ^ k = (q : ℂ) ^ m := by
    rw [hk, pow_mul, hrsqC]
  have hzpow : (q : ℂ) ^ m =
      (q : ℂ) ^ ((∑ t ∈ Finset.univ.filter (cs).IsReflection, (weight t : ℤ)) + c) := by
    rw [← hm, zpow_natCast]
  refine ⟨l, weight, c, m, hred, hmax, hw, hc, hz, hcval, hm, ?_⟩
  exact hpos.trans (congrArg (fun z : ℂ => z • (1 : Module.End ℂ E)) (hpower.trans hzpow))

end Feit.CarterGammaPositiveScalarR28
