import Feit.CarterGammaHeckeRegularOperatorsR25

/-! The explicit regular operators satisfy the full braid relation before any
Hecke evaluator is constructed. Reduced words act literally on the identity
basis vector; right cyclicity then extends equality there to every vector. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaHeckeRegularBraidR25
open CoxeterHeckePresentationR2 CarterGammaHeckeRegularOperatorsR25

section Words
variable {B W R : Type*} [Group W] [CommRing R]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (q : B → R)

theorem left_word_one (ω : List B) (hω : cs.IsReduced ω) :
    word (left cs q) ω (Finsupp.single 1 1) = Finsupp.single (cs.wordProd ω) 1 := by
  induction ω with
  | nil => simp only [word_nil, Module.End.one_apply, CoxeterSystem.wordProd_nil]
  | cons i ω ih =>
    have ht : cs.IsReduced ω := by simpa using hω.drop 1
    have ha : ¬cs.IsLeftDescent (cs.wordProd ω) i := by
      apply cs.not_isLeftDescent_iff.mpr
      simpa only [CoxeterSystem.wordProd_cons, List.length_cons, ← ht.eq] using hω.eq
    rw [word_cons, Module.End.mul_apply, ih ht, left_single, if_neg ha,
      CoxeterSystem.wordProd_cons]

theorem right_word_one (ω : List B) (hω : cs.IsReduced ω) :
    word (right cs q) ω (Finsupp.single 1 1) =
      Finsupp.single (cs.wordProd ω)⁻¹ 1 := by
  induction ω with
  | nil => simp only [word_nil, Module.End.one_apply, CoxeterSystem.wordProd_nil, inv_one]
  | cons i ω ih =>
    have ht : cs.IsReduced ω := by simpa using hω.drop 1
    have ha : ¬cs.IsLeftDescent (cs.wordProd ω) i := by
      apply cs.not_isLeftDescent_iff.mpr
      simpa only [CoxeterSystem.wordProd_cons, List.length_cons, ← ht.eq] using hω.eq
    have hr : ¬cs.IsRightDescent (cs.wordProd ω)⁻¹ i := by
      simpa only [CoxeterSystem.isRightDescent_inv_iff] using ha
    rw [word_cons, Module.End.mul_apply, ih ht, right_single, if_neg hr]
    simp only [CoxeterSystem.wordProd_cons, mul_inv_rev, CoxeterSystem.inv_simple]

theorem exists_right_word (w : W) :
    ∃ ω : List B, word (right cs q) ω (Finsupp.single 1 1) = Finsupp.single w 1 := by
  obtain ⟨ω, hω, he⟩ := cs.exists_isReduced w⁻¹
  refine ⟨ω, ?_⟩
  rw [right_word_one cs q ω hω, ← he, inv_inv]

end Words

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

local notation "H" => generated (simple C hBN hroot hgeo longest J rho T hT)
local notation "cs" => system C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
local notation "M" => CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin

variable {R : Type*} [CommRing R] (q : T → R)
  (hodd : ∀ i j, ¬Even ((CarterGammaCoxeterPresentationR17.matrix
    C hBN hroot hgeo longest J rho T hT hlin) i j) → q i = q j)

include hodd in
theorem left_word_mul_right (ω : List T) (j : T) :
    word (left (cs) q) ω * right (cs) q j =
      right (cs) q j * word (left (cs) q) ω := by
  induction ω with
  | nil => simp only [word_nil, one_mul, mul_one]
  | cons i ω ih =>
    rw [word_cons, mul_assoc, ih, ← mul_assoc,
      left_mul_right C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen q hodd i j,
      mul_assoc]

include hodd in
theorem left_word_mul_right_word (ω τ : List T) :
    word (left (cs) q) ω * word (right (cs) q) τ =
      word (right (cs) q) τ * word (left (cs) q) ω := by
  induction τ with
  | nil => simp only [word_nil, one_mul, mul_one]
  | cons j τ ih =>
    rw [word_cons, ← mul_assoc,
      left_word_mul_right C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen q hodd ω j,
      mul_assoc, ih, ← mul_assoc]

include hodd in
theorem left_word_eq_of_one (ω τ : List T)
    (he : word (left (cs) q) ω (Finsupp.single 1 1) =
      word (left (cs) q) τ (Finsupp.single 1 1)) :
    word (left (cs) q) ω = word (left (cs) q) τ := by
  apply (Finsupp.basisSingleOne : Module.Basis H R (H →₀ R)).ext
  intro w
  change word (left (cs) q) ω (Finsupp.single w 1) =
    word (left (cs) q) τ (Finsupp.single w 1)
  obtain ⟨υ, hυ⟩ := exists_right_word (cs) q w
  rw [← hυ]
  calc
    _ = word (right (cs) q) υ (word (left (cs) q) ω (Finsupp.single 1 1)) :=
      congrArg (fun a : Module.End R (H →₀ R) => a (Finsupp.single 1 1))
        (left_word_mul_right_word C hBN hroot hgeo longest J hJ rho
          T hT hlin hext hgen q hodd ω υ)
    _ = word (right (cs) q) υ (word (left (cs) q) τ (Finsupp.single 1 1)) :=
      congrArg (fun v : H →₀ R =>
        (word (right (cs) q) υ : Module.End R (H →₀ R)) v) he
    _ = _ := (congrArg (fun a : Module.End R (H →₀ R) => a (Finsupp.single 1 1))
      (left_word_mul_right_word C hBN hroot hgeo longest J hJ rho
        T hT hlin hext hgen q hodd τ υ)).symm

include hodd in
theorem left_braid (i j : T) :
    word (left (cs) q) (CoxeterSystem.braidWord M i j) =
      word (left (cs) q) (CoxeterSystem.braidWord M j i) := by
  apply left_word_eq_of_one C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen q hodd
  have ha : (cs).IsReduced (CoxeterSystem.braidWord M i j) := by
    apply (system_isReduced_iff C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen _).mpr
    exact CarterGammaAlternatingMinimumR17.alternating_reduced
      C hBN hroot hgeo longest J hJ rho T hT hext hgen i j (M i j) le_rfl
  have hb : (cs).IsReduced (CoxeterSystem.braidWord M j i) := by
    apply (system_isReduced_iff C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen _).mpr
    exact CarterGammaAlternatingMinimumR17.alternating_reduced
      C hBN hroot hgeo longest J hJ rho T hT hext hgen j i (M j i) le_rfl
  rw [left_word_one (cs) q _ ha, left_word_one (cs) q _ hb,
    CoxeterSystem.wordProd_braidWord_eq]

end Feit.CarterGammaHeckeRegularBraidR25
