import Feit.CarterGammaLongestSplitScalarR27
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.RingDivision

/-! The actual integral longest-square matrix descends its scalar to a
polynomial. Its SAME residue representation forces evaluation at one to be
one, removing the constant-unit ambiguity in the determinant power equation.
The supplied split equivalence over RatFunc Complex is retained; this is not
a descent from an algebraic-closure splitting or a SAME-v specialization. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaLongestMonomialScalarR27
open CarterGammaLongestSplitScalarR27

private theorem polynomial_monomial (p : Polynomial ℂ) {n e : ℕ}
    (hn : 0 < n) (hp : p ^ n = (Polynomial.X : Polynomial ℂ) ^ e)
    (h1 : p.eval 1 = 1) :
    ∃ k : ℕ, p = (Polynomial.X : Polynomial ℂ) ^ k ∧ n * k = e := by
  have hdvd : p ∣ (Polynomial.X : Polynomial ℂ) ^ e := by
    rw [← hp]
    exact dvd_pow_self p (Nat.ne_of_gt hn)
  obtain ⟨k, _hk, u, hu⟩ := (dvd_prime_pow Polynomial.prime_X e).mp hdvd
  obtain ⟨c, _hc, hC⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hC] at hu
  have hc1 : c = 1 := by
    have hv := congrArg (Polynomial.eval (1 : ℂ)) hu
    simpa only [Polynomial.eval_mul, h1, Polynomial.eval_C, one_mul,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow] using hv
  have hpk : p = (Polynomial.X : Polynomial ℂ) ^ k := by
    simpa only [hc1, map_one, mul_one] using hu
  refine ⟨k, hpk, ?_⟩
  have hdeg := congrArg Polynomial.natDegree hp
  simpa only [hpk, Polynomial.natDegree_pow, Polynomial.natDegree_X_pow, Polynomial.natDegree_X, mul_one] using hdeg

private theorem matrix_scalar_monomial {n N : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (z : RatFunc ℂ)
    (hA : A.map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) = z • 1)
    (h1 : A.map (Polynomial.evalRingHom (1 : ℂ)) = 1)
    (hz : z ^ n =
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X : Polynomial ℂ)) ^ (2 * N)) :
    ∃ k : ℕ, z =
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X : Polynomial ℂ)) ^ k ∧
      n * k = 2 * N := by
  let j : Fin n := ⟨0, hn⟩
  let p : Polynomial ℂ := A j j
  have hpz : algebraMap (Polynomial ℂ) (RatFunc ℂ) p = z := by
    have hd := congrArg (fun M : Matrix (Fin n) (Fin n) (RatFunc ℂ) => M j j) hA
    simpa only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] using hd
  have hp1 : p.eval 1 = 1 := by
    have hd := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M j j) h1
    simpa only [Matrix.map_apply, Matrix.one_apply_eq, Polynomial.coe_evalRingHom] using hd
  have hppow : p ^ n = (Polynomial.X : Polynomial ℂ) ^ (2 * N) := by
    apply RatFunc.algebraMap_injective ℂ
    simpa only [map_pow, hpz] using hz
  obtain ⟨k, hpk, hk⟩ := polynomial_monomial p hn hppow hp1
  refine ⟨k, ?_, hk⟩
  rw [← hpz, hpk, map_pow]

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

/-- The SAME integral bundle fixes the longest-square scalar as a literal monomial. -/
theorem exists_longest_monomial_scalar :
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
        (Rbar : Representation ℂ W (Fin n → ℂ)) (weight : W → ℕ) (N k : ℕ),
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
            ∑ t ∈ (Finset.univ.filter (cs).IsReflection), (weight t : ℂ) * Rbar.character t := by
  classical
  letI : Fintype W := Fintype.ofFinite _
  obtain ⟨l, hred, hmax, hdata⟩ :=
    CarterGammaLongestSplitScalarR27.exists_longest_scalar_determinant
      (V := V) (B := B) C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
  refine ⟨l, hred, hmax, ?_⟩
  intro a ha Phi
  obtain ⟨n, bK, A, Rbar, weight, N, z, hn, hA, hR, hw, hc, hz, hs, hpow, ht⟩ :=
    hdata a ha Phi
  have hnpos : 0 < n := by
    rw [hn]
    exact Module.finrank_pos
  let q : T → Polynomial ℂ := fun i => Polynomial.X ^ a i
  let Δ := word (generator (Polynomial ℂ) M q) l
  have hcoeff :
      HeckeScalarExtensionR18.coefficientMap (Polynomial ℂ) (RatFunc ℂ) M q (Δ ^ 2) =
        word (generator (RatFunc ℂ) M
          (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ) (q i))) l ^ 2 := by
    simp only [Δ, word, map_pow, map_list_prod, List.map_map, Function.comp_def,
      HeckeScalarExtensionR18.coefficientMap_generator]
  have hscalar : (A (Δ ^ 2)).map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) = z • 1 := by
    rw [hA, hcoeff, hs, map_smul, LinearMap.toMatrix_one]
  let F : CoxeterHeckePresentationR2.Algebra (Polynomial ℂ) M q →*
      Module.End ℂ (Fin n → ℂ) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ]
      Module.End ℂ (Fin n → ℂ)).toMonoidHom.comp
        ((Polynomial.evalRingHom (1 : ℂ)).mapMatrix.toMonoidHom.comp A.toMonoidHom)
  have hgenF (i : T) : F (generator (Polynomial ℂ) M q i) = Rbar ((cs).simple i) :=
    (hR i).symm
  have hword : F Δ = Rbar ((cs).wordProd l) := by
    simp only [Δ, word, CoxeterSystem.wordProd, map_list_prod, List.map_map,
      Function.comp_def, hgenF]
  have hmax' : ∀ w : W, (cs).length w ≤ (cs).length ((cs).wordProd l) := by
    simpa only [hred.eq] using hmax
  have hsquare : ((cs).wordProd l) ^ 2 = 1 := by
    simpa only [pow_two] using
      CarterGammaLongestSimpleConjugationR26.maximal_square
        C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen ((cs).wordProd l) hmax'
  have hF : F (Δ ^ 2) = 1 := by
    rw [map_pow, hword, ← map_pow, hsquare, map_one]
  have heval : (A (Δ ^ 2)).map (Polynomial.evalRingHom (1 : ℂ)) = 1 := by
    apply (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ]
      Module.End ℂ (Fin n → ℂ)).injective
    change F (Δ ^ 2) = Matrix.toLinAlgEquiv' (1 : Matrix (Fin n) (Fin n) ℂ)
    simpa only [map_one] using hF
  obtain ⟨k, hkz, hk⟩ := matrix_scalar_monomial hnpos (A (Δ ^ 2)) z hscalar heval hpow
  refine ⟨n, bK, A, Rbar, weight, N, k, hn, hA, hR, hw, hc, hz, ?_, hk, ht⟩
  exact hs.trans (congrArg (fun c : RatFunc ℂ => c •
    (1 : Module.End (RatFunc ℂ) V)) hkz)

end Feit.CarterGammaLongestMonomialScalarR27
