import Feit.CarterGammaLongestHeckeCentralR26
import Feit.CarterGammaLongestWeightedDeterminantR26
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-! The literal selected block of an explicitly supplied split decomposition
gives a simple action on the SAME vector space. The actual longest square is a
unique scalar there, and the actual weighted determinant gives its power.
Construction of the split decomposition, original q-exponents, and the SAME-v
specialization/Tits identification remain separate obligations. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaLongestSplitScalarR27

section SplitBlock
variable {K H V B : Type*} [Field K] [Ring H] [Algebra K H]
  [AddCommGroup V] [Module K V] [Ring B] [Algebra K B]

/-- The fixed first block, without a second choice of action. -/
def splitAction (Phi : H ≃ₐ[K] (Module.End K V × B)) : H →ₐ[K] Module.End K V :=
  (AlgHom.fst K (Module.End K V) B).comp Phi.toAlgHom

theorem splitAction_surjective (Phi : H ≃ₐ[K] (Module.End K V × B)) :
    Function.Surjective (splitAction Phi) := by
  intro f
  refine ⟨Phi.symm (f, 0), ?_⟩
  change (Phi (Phi.symm (f, 0))).1 = f
  rw [Phi.apply_symm_apply]

/-- Simplicity follows from the derived full endomorphism image. -/
theorem splitAction_simple [Nontrivial V] (Phi : H ≃ₐ[K] (Module.End K V × B)) :
    letI := Module.compHom V (splitAction Phi).toRingHom
    IsSimpleModule H V := by
  letI := Module.compHom V (splitAction Phi).toRingHom
  apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
  refine ⟨inferInstance, ?_⟩
  intro v hv w
  obtain ⟨f, hf⟩ := IsSimpleModule.toSpanSingleton_surjective (Module.End K V) hv w
  obtain ⟨a, ha⟩ := splitAction_surjective Phi f
  refine ⟨a, ?_⟩
  change splitAction Phi a v = w
  rw [ha]
  exact hf

/-- A central element acts by a unique scalar on the same split block. -/
theorem splitAction_scalar_of_central [Nontrivial V]
    (Phi : H ≃ₐ[K] (Module.End K V × B)) (x : H)
    (hx : ∀ y : H, x * y = y * x) :
    ∃! z : K, splitAction Phi x = z • 1 := by
  have hc : splitAction Phi x ∈ Set.center (Module.End K V) := by
    apply Semigroup.mem_center_iff.mpr
    intro f
    obtain ⟨y, rfl⟩ := splitAction_surjective Phi f
    simpa only [map_mul] using congrArg (splitAction Phi) (hx y).symm
  obtain ⟨z, hz, he⟩ := Module.End.mem_center_iff.mp hc
  have hs : splitAction Phi x = z • 1 := by
    simpa only [Module.End.smulLeft_eq, Module.End.one_eq_id] using he
  refine ⟨z, hs, ?_⟩
  intro z' hz'
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply smul_left_injective K hv
  simpa only [LinearMap.smul_apply, Module.End.one_apply] using
    congrArg (fun f : Module.End K V => f v) (hz'.symm.trans hs)
end SplitBlock

open CoxeterHeckePresentationR2 CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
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

/-- Actual longest-square centrality supplies the scalar, not an extra premise. -/
theorem maximal_word_square_scalar
    (K : Type*) [Field K] (q : T → K)
    (hodd : ∀ i j, ¬Even (M i j) → q i = q j)
    {V B : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]
    [Ring B] [Algebra K B]
    (Phi : CoxeterHeckePresentationR2.Algebra K M q ≃ₐ[K] (Module.End K V × B))
    (l : List T) (hl : (cs).IsReduced l)
    (hmax : ∀ w : W, (cs).length w ≤ (cs).length ((cs).wordProd l)) :
    ∃! z : K, splitAction Phi (word (generator K M q) l ^ 2) = z • 1 := by
  apply splitAction_scalar_of_central
  exact CarterGammaLongestHeckeCentralR26.maximal_word_square_central
    C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen K q hodd l hl hmax

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℂ) V]
  [FiniteDimensional (RatFunc ℂ) V] [Nontrivial V]
  {B : Type*} [Ring B] [Algebra (RatFunc ℂ) B]

/-- The same word and fixed split action retain the actual integral matrices,
residue character, and reflection weights, now with the scalar power equation. -/
theorem exists_longest_scalar_determinant :
    letI : Fintype W := Fintype.ofFinite _
    ∃ l : List T, (cs).IsReduced l ∧ (∀ w : W, (cs).length w ≤ l.length) ∧
      ∀ (a : T → ℕ) (ha : ∀ i j, ¬Even (M i j) → a i = a j)
        (Phi : CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) M
          (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
            ((Polynomial.X : Polynomial ℂ) ^ a i)) ≃ₐ[RatFunc ℂ]
              (Module.End (RatFunc ℂ) V × B)),
      ∃ (n : ℕ) (bK : Module.Basis (Fin n) (RatFunc ℂ) V)
        (A : CoxeterHeckePresentationR2.Algebra (Polynomial ℂ) M
          (fun i => (Polynomial.X : Polynomial ℂ) ^ a i) →ₐ[Polynomial ℂ]
            Matrix (Fin n) (Fin n) (Polynomial ℂ))
        (Rbar : Representation ℂ W (Fin n → ℂ)) (weight : W → ℕ) (N : ℕ) (z : RatFunc ℂ),
        n = Module.finrank (RatFunc ℂ) V ∧
        (∀ x, (A x).map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
          LinearMap.toMatrix bK bK (splitAction Phi
            (HeckeScalarExtensionR18.coefficientMap (Polynomial ℂ) (RatFunc ℂ) M
              (fun i => (Polynomial.X : Polynomial ℂ) ^ a i) x))) ∧
        (∀ i, Rbar ((cs).simple i) = Matrix.toLinAlgEquiv'
          ((A (generator (Polynomial ℂ) M
            (fun j => (Polynomial.X : Polynomial ℂ) ^ a j) i)).map
              (Polynomial.evalRingHom (1 : ℂ)))) ∧
        (∀ i, weight ((cs).simple i) = a i) ∧
        (∀ w t, weight (w * t * w⁻¹) = weight t) ∧
        (∀ t, ¬(cs).IsReflection t → weight t = 0) ∧
        splitAction Phi (word (generator (RatFunc ℂ) M
          (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
            ((Polynomial.X : Polynomial ℂ) ^ a i))) l ^ 2) = z • 1 ∧
        z ^ n = (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X : Polynomial ℂ)) ^ (2 * N) ∧
        (2 : ℂ) * (N : ℂ) =
          (n : ℂ) * (∑ t ∈ (Finset.univ.filter (cs).IsReflection), (weight t : ℂ)) +
            ∑ t ∈ (Finset.univ.filter (cs).IsReflection), (weight t : ℂ) * Rbar.character t := by
  classical
  letI : Fintype W := Fintype.ofFinite _
  obtain ⟨l, hred, hmax, hdata⟩ :=
    CarterGammaLongestWeightedDeterminantR26.exists_longest_weighted_determinant
      (V := V) C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
  refine ⟨l, hred, hmax, ?_⟩
  intro a ha Phi
  obtain ⟨n, bK, A, Rbar, weight, N, hn, hA, hR, hw, hc, hz, hd, ht⟩ :=
    hdata a ha (splitAction Phi)
  let q : T → RatFunc ℂ := fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
    ((Polynomial.X : Polynomial ℂ) ^ a i)
  have hodd : ∀ i j, ¬Even (M i j) → q i = q j := by
    intro i j hij
    simp only [q, ha i j hij]
  have hmax' : ∀ w : W, (cs).length w ≤ (cs).length ((cs).wordProd l) := by
    simpa only [hred.eq] using hmax
  obtain ⟨z, hs, _hu⟩ := maximal_word_square_scalar C hBN hroot hgeo longest J hJ
    rho T hT hlin hext hgen (RatFunc ℂ) q hodd Phi l hred hmax'
  refine ⟨n, bK, A, Rbar, weight, N, z, hn, hA, hR, hw, hc, hz, hs, ?_, ht⟩
  let F : CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) M q →ₐ[RatFunc ℂ]
      Matrix (Fin n) (Fin n) (RatFunc ℂ) :=
    (LinearMap.toMatrixAlgEquiv bK).toAlgHom.comp (splitAction Phi)
  have hFs : F (word (generator (RatFunc ℂ) M q) l ^ 2) = z • 1 := by
    change LinearMap.toMatrix bK bK (splitAction Phi
      (word (generator (RatFunc ℂ) M q) l ^ 2)) = z • 1
    rw [hs, map_smul, LinearMap.toMatrix_one]
  calc
    z ^ n = (z • (1 : Matrix (Fin n) (Fin n) (RatFunc ℂ))).det := by
      simp only [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
    _ = (F (word (generator (RatFunc ℂ) M q) l ^ 2)).det := congrArg Matrix.det hFs.symm
    _ = (F (word (generator (RatFunc ℂ) M q) l)).det ^ 2 := by rw [map_pow, Matrix.det_pow]
    _ = _ := hd

end Feit.CarterGammaLongestSplitScalarR27
