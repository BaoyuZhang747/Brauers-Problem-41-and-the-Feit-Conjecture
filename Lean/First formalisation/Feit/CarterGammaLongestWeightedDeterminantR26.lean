import Feit.CarterGammaHeckePolynomialSpecializationR25
import Feit.CarterGammaReflectionParameterR25

/-! The SAME original longest relative word, chosen before all weights, gives
the squared generic determinant and the weighted trace of its actual residue.
The structural exponents and generic action remain explicit; the residue is
not asserted to be the manuscript's irreducible label. -/
noncomputable section
open scoped Classical BigOperators Polynomial
namespace Feit.CarterGammaLongestWeightedDeterminantR26
open CoxeterHeckePresentationR2

theorem det_word_sq {R S B : Type*} [CommRing R] [Monoid S]
    (n : ℕ) (F : S →* Matrix (Fin n) (Fin n) R) (g : B → S)
    (x : R) (a c : B → ℕ)
    (h : ∀ i, (F (g i)).det = (-1 : R) ^ (n - c i) * (x ^ a i) ^ c i)
    (l : List B) :
    (F (word g l)).det ^ 2 = x ^ (2 * (l.map (fun i => a i * c i)).sum) := by
  have hi (i : B) : (F (g i)).det ^ 2 = x ^ (2 * (a i * c i)) := by
    have hs : ((-1 : R) ^ (n - c i)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm (n - c i) 2, pow_mul, neg_one_sq, one_pow]
    rw [h i, mul_pow, hs, one_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    change (F (g i * word g l)).det ^ 2 =
      x ^ (2 * (a i * c i + (l.map (fun j => a j * c j)).sum))
    rw [map_mul, Matrix.det_mul, mul_pow, hi i, ih, ← pow_add]
    congr 1
    ring

theorem weighted_count_sum {B : Type*} (a c : B → ℕ) (n : ℕ)
    (χ : B → ℂ) (hc : ∀ i, (2 : ℂ) * (c i : ℂ) = (n : ℂ) + χ i)
    (l : List B) :
    (2 : ℂ) * ((l.map (fun i => a i * c i)).sum : ℕ) =
      (l.map (fun i => (a i : ℂ) * ((n : ℂ) + χ i))).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
    rw [mul_add, ih, ← hc i]
    ring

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
  {V : Type*} [AddCommGroup V] [Module (RatFunc ℂ) V]
  [FiniteDimensional (RatFunc ℂ) V]

local notation "M" => CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin
local notation "W" => generated (simple C hBN hroot hgeo longest J rho T hT)
local notation "cs" => system C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen

/-- One original longest word works for every structural exponent family and
every prescribed finite generic action. The actual integral/residue comparison
is retained alongside the reflection-weighted determinant equation. -/
theorem exists_longest_weighted_determinant :
    letI : Fintype W := Fintype.ofFinite _
    ∃ l : List T, (cs).IsReduced l ∧ (∀ w : W, (cs).length w ≤ l.length) ∧
      ∀ (a : T → ℕ) (ha : ∀ i j, ¬Even (M i j) → a i = a j)
        (rhoGeneric : CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) M
          (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
            ((Polynomial.X : Polynomial ℂ) ^ a i)) →ₐ[RatFunc ℂ] Module.End (RatFunc ℂ) V),
      ∃ (n : ℕ) (bK : Module.Basis (Fin n) (RatFunc ℂ) V)
        (A : CoxeterHeckePresentationR2.Algebra (Polynomial ℂ) M
          (fun i => (Polynomial.X : Polynomial ℂ) ^ a i) →ₐ[Polynomial ℂ]
            Matrix (Fin n) (Fin n) (Polynomial ℂ))
        (Rbar : Representation ℂ W (Fin n → ℂ)) (weight : W → ℕ) (N : ℕ),
        n = Module.finrank (RatFunc ℂ) V ∧
        (∀ x, (A x).map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
          LinearMap.toMatrix bK bK (rhoGeneric
            (HeckeScalarExtensionR18.coefficientMap (Polynomial ℂ) (RatFunc ℂ) M
              (fun i => (Polynomial.X : Polynomial ℂ) ^ a i) x))) ∧
        (∀ i, Rbar ((cs).simple i) = Matrix.toLinAlgEquiv'
          ((A (generator (Polynomial ℂ) M
            (fun j => (Polynomial.X : Polynomial ℂ) ^ a j) i)).map
              (Polynomial.evalRingHom (1 : ℂ)))) ∧
        (∀ i, weight ((cs).simple i) = a i) ∧
        (∀ w t, weight (w * t * w⁻¹) = weight t) ∧
        (∀ t, ¬(cs).IsReflection t → weight t = 0) ∧
        (LinearMap.toMatrix bK bK (rhoGeneric
          (word (generator (RatFunc ℂ) M
            (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
              ((Polynomial.X : Polynomial ℂ) ^ a i))) l))).det ^ 2 =
            (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X : Polynomial ℂ)) ^ (2 * N) ∧
        (2 : ℂ) * (N : ℂ) =
          (n : ℂ) * (∑ t ∈ (Finset.univ.filter (cs).IsReflection), (weight t : ℂ)) +
            ∑ t ∈ (Finset.univ.filter (cs).IsReflection), (weight t : ℂ) * Rbar.character t := by
  classical
  letI : Fintype W := Fintype.ofFinite _
  obtain ⟨l, hred, hmax, hsums⟩ :=
    CarterGammaLongestReflectionEnumerationR24.exists_longest_word_class_sums
      (A := ℂ) C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
  refine ⟨l, hred, hmax, ?_⟩
  intro a ha rhoGeneric
  obtain ⟨L, n, bO, bK, A, Rbar, _hFG, _hspan, _hb, hn, hA, hR, hcount⟩ :=
    CarterGammaHeckePolynomialSpecializationR25.exists_polynomial_specialization
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen a ha rhoGeneric
  choose c hc hd hK ht using hcount
  obtain ⟨weight, hw, hconj, hzero, _hvals⟩ :=
    CarterGammaReflectionParameterR25.exists_class_parameter (cs) a ha
  let N : ℕ := (l.map (fun i => a i * c i)).sum
  refine ⟨n, bK, A, Rbar, weight, N, hn, hA, hR, hw, hconj, hzero, ?_, ?_⟩
  · let F : CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) M
        (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
          ((Polynomial.X : Polynomial ℂ) ^ a i)) →ₐ[RatFunc ℂ]
          Matrix (Fin n) (Fin n) (RatFunc ℂ) :=
      (LinearMap.toMatrixAlgEquiv bK).toAlgHom.comp rhoGeneric
    have hf (i : T) : (F (generator (RatFunc ℂ) M
        (fun j => algebraMap (Polynomial ℂ) (RatFunc ℂ)
          ((Polynomial.X : Polynomial ℂ) ^ a j)) i)).det =
        (-1 : RatFunc ℂ) ^ (n - c i) *
          ((algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X : Polynomial ℂ)) ^ a i) ^ c i := by
      calc
        _ = (LinearMap.toMatrix bK bK (rhoGeneric (generator (RatFunc ℂ) M
          (fun j => algebraMap (Polynomial ℂ) (RatFunc ℂ)
            ((Polynomial.X : Polynomial ℂ) ^ a j)) i))).det := rfl
        _ = _ := by simpa only [map_pow] using hK i
    exact det_word_sq n F.toMonoidHom _ _ a c hf l
  · let f : W → ℂ := fun t => (weight t : ℂ) * ((n : ℂ) + Rbar.character t)
    have hf : ∀ w t, f (w * t * w⁻¹) = f t := by
      intro w t
      simp only [f, hconj, Representation.char_conj]
    have he : (l.map (fun i => f ((cs).simple i))).sum =
        (l.map (fun i => (a i : ℂ) * ((n : ℂ) + Rbar.character ((cs).simple i)))).sum := by
      simp only [f, hw]
    calc
      (2 : ℂ) * (N : ℂ) =
          (l.map (fun i => (a i : ℂ) * ((n : ℂ) + Rbar.character ((cs).simple i)))).sum :=
        weighted_count_sum a c n _ ht l
      _ = ∑ t ∈ (Finset.univ.filter (cs).IsReflection), f t := he.symm.trans (hsums f hf).symm
      _ = _ := by
        simp only [f, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring

end Feit.CarterGammaLongestWeightedDeterminantR26
