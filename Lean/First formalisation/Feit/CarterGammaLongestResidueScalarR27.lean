import Feit.CoxeterHeckeWordDerivativeR27
import Feit.CarterGammaLongestMonomialScalarR27
import Feit.WeightedInvolutionCharacterScalarR24

/-! The SAME integral bundle gives a weighted reflection operator on the whole
residue representation.  Every actual irreducible occurrence has the literal
integer scalar k-L.  No residue simplicity or deformation label is assumed;
the supplied split equivalence over RatFunc Complex remains explicit. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterGammaLongestResidueScalarR27
open CarterGammaLongestSplitScalarR27 CoxeterHeckeWordDerivativeR27

private theorem occurrence_scalar {W : Type*} [Group W] [Fintype W] {n : ℕ}
    (Rbar : Representation ℂ W (Fin n → ℂ)) (weight : W → ℕ)
    (hc : ∀ w t, weight (w * t * w⁻¹) = weight t) (c : ℂ)
    (hoperator : (∑ t : W, (weight t : ℂ) • Rbar t) =
      c • (1 : Module.End ℂ (Fin n → ℂ)))
    (χ : OrdinaryIrreducibleCharacter W)
    (f : Representation.IntertwiningMap χ.representation Rbar) (hf : f ≠ 0) :
    WeightedInvolutionCharacterScalarR24.scalar (fun t => (weight t : ℤ)) χ = c := by
  have hχ : (∑ t : W, (weight t : ℂ) • χ.representation t) =
      WeightedInvolutionCharacterScalarR24.scalar (fun t => (weight t : ℤ)) χ •
        (1 : Module.End ℂ (Fin χ.dimension → ℂ)) := by
    simpa only [Int.cast_natCast] using
      WeightedInvolutionCharacterScalarR24.weighted_sum_eq_scalar
        (fun t => (weight t : ℤ)) (fun w t => congrArg (fun z : ℕ => (z : ℤ)) (hc w t)) χ
  have hnonzero : ∃ x, f x ≠ 0 := by
    by_contra! h
    apply hf
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    exact h
  obtain ⟨x, hx⟩ := hnonzero
  apply smul_left_injective ℂ hx
  calc
    WeightedInvolutionCharacterScalarR24.scalar (fun t => (weight t : ℤ)) χ • f x =
        f ((WeightedInvolutionCharacterScalarR24.scalar (fun t => (weight t : ℤ)) χ •
          (1 : Module.End ℂ (Fin χ.dimension → ℂ))) x) := by
      simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul]
    _ = f ((∑ t : W, (weight t : ℂ) • χ.representation t) x) :=
      congrArg (fun A : Module.End ℂ (Fin χ.dimension → ℂ) => f (A x)) hχ.symm
    _ = (∑ t : W, (weight t : ℂ) • Rbar t) (f x) := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
        Representation.IntertwiningMap.isIntertwining]
    _ = c • f x := by rw [hoperator]; rfl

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

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℂ) V]
  [FiniteDimensional (RatFunc ℂ) V] [Nontrivial V]
  {B : Type*} [Ring B] [Algebra (RatFunc ℂ) B]

private theorem maximal_word_reverse (a : T → ℕ)
    (ha : ∀ i j, ¬Even (M i j) → a i = a j) (l : List T)
    (hred : (cs).IsReduced l) (hmax : ∀ w : W, (cs).length w ≤ l.length) :
    word (generator (Polynomial ℂ) M (fun i => (Polynomial.X : Polynomial ℂ) ^ a i))
      l.reverse =
        word (generator (Polynomial ℂ) M (fun i => (Polynomial.X : Polynomial ℂ) ^ a i)) l := by
  let q : T → Polynomial ℂ := fun i => Polynomial.X ^ a i
  have hodd : ∀ i j, ¬Even (M i j) → q i = q j := by
    intro i j hij
    simp only [q, ha i j hij]
  apply (CarterGammaHeckeBasisR25.coordinateEquiv C hBN hroot hgeo longest J hJ
    rho T hT hlin hext hgen (Polynomial ℂ) q hodd).injective
  change CarterGammaHeckeBasisR25.regularAction C hBN hroot hgeo longest J hJ
    rho T hT hlin hext hgen (Polynomial ℂ) q hodd
      (word (generator (Polynomial ℂ) M q) l.reverse) (Finsupp.single 1 1) =
    CarterGammaHeckeBasisR25.regularAction C hBN hroot hgeo longest J hJ
      rho T hT hlin hext hgen (Polynomial ℂ) q hodd
        (word (generator (Polynomial ℂ) M q) l) (Finsupp.single 1 1)
  rw [CarterGammaHeckeBasisR25.regularAction_word,
    CarterGammaHeckeBasisR25.regularAction_word,
    CarterGammaHeckeRegularBraidR25.left_word_one (cs) q l.reverse hred.reverse,
    CarterGammaHeckeRegularBraidR25.left_word_one (cs) q l hred,
    CoxeterSystem.wordProd_reverse]
  have hmax' : ∀ w : W, (cs).length w ≤ (cs).length ((cs).wordProd l) := by
    simpa only [hred.eq] using hmax
  have hsq := CarterGammaLongestSimpleConjugationR26.maximal_square
    C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen ((cs).wordProd l) hmax'
  have hinv : ((cs).wordProd l)⁻¹ = (cs).wordProd l := by
    calc
      ((cs).wordProd l)⁻¹ = ((cs).wordProd l)⁻¹ * 1 := (mul_one _).symm
      _ = ((cs).wordProd l)⁻¹ * ((cs).wordProd l * (cs).wordProd l) :=
        congrArg (fun w : W => ((cs).wordProd l)⁻¹ * w) hsq.symm
      _ = (cs).wordProd l := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  rw [hinv]

/-- The SAME bundle determines one integer scalar on every actual residue occurrence. -/
theorem exists_longest_residue_scalar :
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
        (Rbar : Representation ℂ W (Fin n → ℂ)) (weight : W → ℕ) (N k : ℕ) (c : ℤ),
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
            ((Polynomial.X : Polynomial ℂ) ^ a i))) l ^ 2) =
            (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X : Polynomial ℂ)) ^ k • 1 ∧
        n * k = 2 * N ∧
        (2 : ℂ) * (N : ℂ) =
          (n : ℂ) * (∑ t ∈ (Finset.univ.filter (cs).IsReflection), (weight t : ℂ)) +
            ∑ t ∈ (Finset.univ.filter (cs).IsReflection), (weight t : ℂ) * Rbar.character t ∧
        (k : ℤ) = (∑ t ∈ (Finset.univ.filter (cs).IsReflection), (weight t : ℤ)) + c ∧
        (∑ t ∈ (Finset.univ.filter (cs).IsReflection), (weight t : ℂ) • Rbar t) =
          (c : ℂ) • (1 : Module.End ℂ (Fin n → ℂ)) ∧
        ∀ (χ : OrdinaryIrreducibleCharacter W)
          (f : Representation.IntertwiningMap χ.representation Rbar), f ≠ 0 →
            WeightedInvolutionCharacterScalarR24.scalar (fun t => (weight t : ℤ)) χ =
              (c : ℂ) := by
  classical
  letI : Fintype W := Fintype.ofFinite _
  obtain ⟨l, hred, hmax, hdata⟩ :=
    CarterGammaLongestMonomialScalarR27.exists_longest_monomial_scalar
      (V := V) (B := B) C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
  refine ⟨l, hred, hmax, ?_⟩
  intro a ha Phi
  obtain ⟨n, bK, A, Rbar, weight, N, k, hn, hA, hR, hw, hconj, hzero, hs, hNk, htrace⟩ :=
    hdata a ha Phi
  let q : T → Polynomial ℂ := fun i => Polynomial.X ^ a i
  let Δ := word (generator (Polynomial ℂ) M q) l
  have hcoeff :
      HeckeScalarExtensionR18.coefficientMap (Polynomial ℂ) (RatFunc ℂ) M q (Δ ^ 2) =
        word (generator (RatFunc ℂ) M
          (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ) (q i))) l ^ 2 := by
    simp only [Δ, word, map_pow, map_list_prod, List.map_map, Function.comp_def,
      HeckeScalarExtensionR18.coefficientMap_generator]
  have hscalar : (A (Δ ^ 2)).map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X : Polynomial ℂ)) ^ k • 1 := by
    rw [hA, hcoeff, hs, map_smul, LinearMap.toMatrix_one]
  have hpoly : A (Δ ^ 2) =
      algebraMap (Polynomial ℂ) (Matrix (Fin n) (Fin n) (Polynomial ℂ))
        ((Polynomial.X : Polynomial ℂ) ^ k) := by
    apply Matrix.ext
    intro i j
    apply RatFunc.algebraMap_injective ℂ
    have hv := congrArg (fun mat : Matrix (Fin n) (Fin n) (RatFunc ℂ) => mat i j) hscalar
    by_cases hij : i = j <;>
      simpa [Matrix.map_apply, Matrix.smul_apply, Matrix.algebraMap_matrix_apply,
        Matrix.one_apply, hij, smul_eq_mul] using hv
  have hderScalar : derivative (A (Δ ^ 2)) =
      (k : ℂ) • (1 : Module.End ℂ (Fin n → ℂ)) := by
    rw [hpoly, derivative_algebraMap]
    simp [Polynomial.derivative_X_pow]
  have hreverse := maximal_word_reverse C hBN hroot hgeo longest J hJ rho T hT hlin
    hext hgen a ha l hred hmax
  have hpal := palindrome_derivative (cs) a A Rbar weight hR hw hconj l
  rw [hreverse] at hpal
  change derivative (A (Δ * Δ)) = _ at hpal
  rw [← pow_two] at hpal
  have hmax' : ∀ w : W, (cs).length w ≤ (cs).length ((cs).wordProd l) := by
    simpa only [hred.eq] using hmax
  have hset : Finset.univ.filter (cs).IsReflection = ((cs).rightInvSeq l).toFinset := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact (CarterGammaLongestReflectionEnumerationR24.mem_rightInvSeq_iff_of_maximal
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen l hmax' t).symm
  have hder : derivative (A (Δ ^ 2)) =
      ∑ t ∈ (Finset.univ.filter (cs).IsReflection), (weight t : ℂ) • (Rbar t + 1) := by
    rw [hset, List.sum_toFinset _ hred.nodup_rightInvSeq]
    exact hpal
  have hsum : (k : ℂ) • (1 : Module.End ℂ (Fin n → ℂ)) =
      (∑ t ∈ (Finset.univ.filter (cs).IsReflection), (weight t : ℂ) • Rbar t) +
        (∑ t ∈ (Finset.univ.filter (cs).IsReflection), (weight t : ℂ)) • 1 := by
    rw [← hderScalar, hder, Finset.sum_smul]
    simp only [smul_add, Finset.sum_add_distrib]
  let c : ℤ := (k : ℤ) - ∑ t ∈ (Finset.univ.filter (cs).IsReflection), (weight t : ℤ)
  have hcCast : (c : ℂ) = (k : ℂ) -
      ∑ t ∈ (Finset.univ.filter (cs).IsReflection), (weight t : ℂ) := by
    simp [c]
  have hoperator : (∑ t ∈ (Finset.univ.filter (cs).IsReflection), (weight t : ℂ) • Rbar t) =
      (c : ℂ) • (1 : Module.End ℂ (Fin n → ℂ)) := by
    rw [hcCast]
    exact (eq_sub_of_add_eq hsum.symm).trans
      (sub_smul (k : ℂ)
        (∑ t ∈ (Finset.univ.filter (cs).IsReflection), (weight t : ℂ))
        (1 : Module.End ℂ (Fin n → ℂ))).symm
  have hfull : (∑ t : W, (weight t : ℂ) • Rbar t) =
      ∑ t ∈ (Finset.univ.filter (cs).IsReflection), (weight t : ℂ) • Rbar t := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t _ ht
    have hnref : ¬(cs).IsReflection t := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ht
    rw [hzero t hnref, Nat.cast_zero, zero_smul]
  refine ⟨n, bK, A, Rbar, weight, N, k, c, hn, hA, hR, hw, hconj, hzero, hs, hNk,
    htrace, ?_, hoperator, ?_⟩
  · dsimp only [c]
    omega
  · intro χ f hf
    exact occurrence_scalar Rbar weight hconj (c : ℂ) (hfull.trans hoperator) χ f hf

end Feit.CarterGammaLongestResidueScalarR27
