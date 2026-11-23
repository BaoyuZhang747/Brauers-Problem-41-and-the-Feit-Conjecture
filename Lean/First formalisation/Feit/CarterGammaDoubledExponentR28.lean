import Feit.CarterGammaLongestResidueScalarR27

/-! Apply the accepted longest-square calculation with square-root parameters
`y^(2*a_i)`. On each prescribed actual residue occurrence the exponent is
twice the ORIGINAL weighted integer `L+c_v`. No Tits label, positive fibre,
original wall-exponent dictionary or opposition norm is asserted here. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterGammaDoubledExponentR28

private theorem doubled_class_weight {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (a : B → ℕ)
    (w w₂ : W → ℕ)
    (hw : ∀ i, w (cs.simple i) = a i)
    (hw₂ : ∀ i, w₂ (cs.simple i) = 2 * a i)
    (hc : ∀ g t, w (g * t * g⁻¹) = w t)
    (hc₂ : ∀ g t, w₂ (g * t * g⁻¹) = w₂ t)
    (hz : ∀ t, ¬cs.IsReflection t → w t = 0)
    (hz₂ : ∀ t, ¬cs.IsReflection t → w₂ t = 0) :
    ∀ t, w₂ t = 2 * w t := by
  intro t
  by_cases ht : cs.IsReflection t
  · obtain ⟨g, i, rfl⟩ := ht
    rw [hc₂, hc, hw₂, hw]
  · rw [hz₂ t ht, hz t ht, mul_zero]

private theorem class_weight_involution {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W → ℕ)
    (hz : ∀ t, ¬cs.IsReflection t → w t = 0)
    (t : W) (ht : (w t : ℤ) ≠ 0) : t ^ 2 = 1 := by
  have href : cs.IsReflection t := by
    by_contra h
    exact ht (by rw [hz t h]; rfl)
  obtain ⟨g, i, rfl⟩ := href
  rw [conj_pow, cs.simple_sq, mul_one, mul_inv_cancel]

private theorem scalar_double {W : Type*} [Group W] [Fintype W]
    (w w₂ : W → ℕ) (h : ∀ t, w₂ t = 2 * w t)
    (χ : OrdinaryIrreducibleCharacter W) :
    WeightedInvolutionCharacterScalarR24.scalar (fun t => (w₂ t : ℤ)) χ =
      2 * WeightedInvolutionCharacterScalarR24.scalar (fun t => (w t : ℤ)) χ := by
  unfold WeightedInvolutionCharacterScalarR24.scalar
  simp only [h, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat,
    Int.cast_mul, Int.cast_ofNat, mul_assoc]
  rw [← Finset.mul_sum]
  ring

open CoxeterHeckePresentationR2 CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterGammaCoxeterSystemR18 CarterGammaCoxeterWordsR18
open InvolutionWordLengthR17 FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open CarterGammaLongestSplitScalarR27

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

/-- The same original relative system and every actual residue occurrence
give the undoubled integer exponent. Its nonnegativity is a conclusion. -/
theorem exists_doubled_exponent :
    letI : Fintype W := Fintype.ofFinite _
    ∃ l : List T, (cs).IsReduced l ∧ (∀ w : W, (cs).length w ≤ l.length) ∧
      ∀ (a : T → ℕ) (ha : ∀ i j, ¬Even (M i j) → a i = a j)
        (Phi : CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) M
          (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
            ((Polynomial.X : Polynomial ℂ) ^ (2 * a i))) ≃ₐ[RatFunc ℂ]
              (Module.End (RatFunc ℂ) V × B)),
      ∃ (n : ℕ) (bK : Module.Basis (Fin n) (RatFunc ℂ) V)
        (A : CoxeterHeckePresentationR2.Algebra (Polynomial ℂ) M
          (fun i => (Polynomial.X : Polynomial ℂ) ^ (2 * a i)) →ₐ[Polynomial ℂ]
            Matrix (Fin n) (Fin n) (Polynomial ℂ))
        (Rbar : Representation ℂ W (Fin n → ℂ)) (weight : W → ℕ) (k : ℕ),
        n = Module.finrank (RatFunc ℂ) V ∧
        (∀ x, (A x).map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
          LinearMap.toMatrix bK bK (splitAction Phi
            (HeckeScalarExtensionR18.coefficientMap (Polynomial ℂ) (RatFunc ℂ) M
              (fun i => (Polynomial.X : Polynomial ℂ) ^ (2 * a i)) x))) ∧
        (∀ i, Rbar ((cs).simple i) = Matrix.toLinAlgEquiv'
          ((A (generator (Polynomial ℂ) M
            (fun j => (Polynomial.X : Polynomial ℂ) ^ (2 * a j)) i)).map
              (Polynomial.evalRingHom (1 : ℂ)))) ∧
        (∀ i, weight ((cs).simple i) = a i) ∧
        (∀ w t, weight (w * t * w⁻¹) = weight t) ∧
        (∀ t, ¬(cs).IsReflection t → weight t = 0) ∧
        splitAction Phi (word (generator (RatFunc ℂ) M
          (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
            ((Polynomial.X : Polynomial ℂ) ^ (2 * a i)))) l ^ 2) =
            (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X : Polynomial ℂ)) ^ k • 1 ∧
        ∀ (χ : OrdinaryIrreducibleCharacter W)
          (f : Representation.IntertwiningMap χ.representation Rbar), f ≠ 0 →
          ∃ (c : ℤ) (m : ℕ),
            (c : ℂ) = WeightedInvolutionCharacterScalarR24.scalar
              (fun t => (weight t : ℤ)) χ ∧
            (m : ℤ) = (∑ t ∈ Finset.univ.filter (cs).IsReflection, (weight t : ℤ)) + c ∧
            k = 2 * m := by
  classical
  letI : Fintype W := Fintype.ofFinite _
  obtain ⟨l, hred, hmax, hdata⟩ :=
    CarterGammaLongestResidueScalarR27.exists_longest_residue_scalar
      (V := V) (B := B) C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
  refine ⟨l, hred, hmax, ?_⟩
  intro a ha Phi
  have ha₂ : ∀ i j, ¬Even (M i j) → 2 * a i = 2 * a j := by
    intro i j hij
    rw [ha i j hij]
  obtain ⟨n, bK, A, Rbar, weight₂, N, k, c₂, hn, hA, hR, hw₂,
    hc₂, hz₂, hs, _hNk, _htrace, hk, _hop, hocc⟩ := hdata (fun i => 2 * a i) ha₂ Phi
  obtain ⟨weight, hw, hc, hz, _hvals⟩ :=
    CarterGammaReflectionParameterR25.exists_class_parameter (cs) a ha
  have hd := doubled_class_weight (cs) a weight weight₂ hw hw₂ hc hc₂ hz hz₂
  refine ⟨n, bK, A, Rbar, weight, k, hn, hA, hR, hw, hc, hz, hs, ?_⟩
  intro χ f hf
  obtain ⟨c, hcval⟩ := WeightedInvolutionCharacterScalarR24.scalar_eq_int
    (fun t => (weight t : ℤ)) (fun g t => congrArg (fun z : ℕ => (z : ℤ)) (hc g t))
    (class_weight_involution (cs) weight hz) χ
  have hdouble : (c₂ : ℂ) = 2 * (c : ℂ) := by
    rw [← hocc χ f hf, scalar_double weight weight₂ hd χ]
    exact congrArg (fun z : ℂ => 2 * z) hcval.symm
  have hcint : c₂ = 2 * c := by exact_mod_cast hdouble
  have hsum : (∑ t ∈ Finset.univ.filter (cs).IsReflection, (weight₂ t : ℤ)) =
      2 * (∑ t ∈ Finset.univ.filter (cs).IsReflection, (weight t : ℤ)) := by
    simp only [hd, Nat.cast_mul, Nat.cast_ofNat]
    rw [Finset.mul_sum]
  have hkint : (k : ℤ) =
      2 * ((∑ t ∈ Finset.univ.filter (cs).IsReflection, (weight t : ℤ)) + c) := by
    rw [hk, hsum, hcint]
    ring
  let e : ℤ := (∑ t ∈ Finset.univ.filter (cs).IsReflection, (weight t : ℤ)) + c
  have he : 0 ≤ e := by dsimp only [e]; omega
  let m := e.toNat
  have hm : (m : ℤ) = e := Int.toNat_of_nonneg he
  refine ⟨c, m, hcval, hm, ?_⟩
  have hkm : (k : ℤ) = 2 * (m : ℤ) := hkint.trans (congrArg (fun z : ℤ => 2 * z) hm.symm)
  exact_mod_cast hkm

end Feit.CarterGammaDoubledExponentR28
