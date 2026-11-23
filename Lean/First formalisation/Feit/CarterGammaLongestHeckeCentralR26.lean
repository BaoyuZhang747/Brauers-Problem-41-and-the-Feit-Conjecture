import Feit.CarterGammaLongestSimpleConjugationR26
import Feit.CarterGammaHeckeBasisR25

/-! The square of the literal Hecke word for ANY maximal reduced word is central
in the SAME presented algebra. Parameters need only the actual odd-braid
compatibility; neither their invertibility nor a q-power formula is used. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaLongestHeckeCentralR26
open CoxeterHeckePresentationR2 CarterGammaHeckeRegularOperatorsR25
open CarterGammaHeckeRegularBraidR25 CarterGammaHeckeBasisR25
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

variable (R : Type*) [CommRing R] (q : T → R)
  (hodd : ∀ i j, ¬Even ((CarterGammaCoxeterPresentationR17.matrix
    C hBN hroot hgeo longest J rho T hT hlin) i j) → q i = q j)

local notation "HQ" => CoxeterHeckePresentationR2.Algebra R M q
local notation "g" => generator R M q
local notation "act" => regularAction C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen R q hodd

include hodd in
theorem word_mul_generator (l : List T) (hl : (cs).IsReduced l) (i j : T)
    (he : (cs).wordProd l * (cs).simple i = (cs).simple j * (cs).wordProd l) :
    word g l * g i = g j * word g l := by
  have hc : IsConj ((cs).simple i) ((cs).simple j) := by
    apply isConj_iff.mpr
    refine ⟨(cs).wordProd l, ?_⟩
    rw [he, mul_assoc, mul_inv_cancel, mul_one]
  have hq : q j = q i :=
    (CarterGammaReflectionParameterR25.parameter_eq_of_isConj (cs) q hodd i j hc).symm
  apply (coordinateEquiv C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen R q hodd).injective
  change act (word g l * g i) (Finsupp.single 1 1) =
    act (g j * word g l) (Finsupp.single 1 1)
  simp only [map_mul, regularAction_word, regularAction_generator]
  change word (left (cs) q) l (left (cs) q i (Finsupp.single 1 1)) =
    left (cs) q j (word (left (cs) q) l (Finsupp.single 1 1))
  rw [left_single_eq_right_single (cs) q i i 1 (by simp only [mul_one, one_mul]) rfl]
  calc
    _ = right (cs) q i (word (left (cs) q) l (Finsupp.single 1 1)) :=
      congrArg (fun a : Module.End R (H →₀ R) => a (Finsupp.single 1 1))
        (left_word_mul_right C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen q hodd l i)
    _ = _ := by
      rw [left_word_one (cs) q l hl]
      exact (left_single_eq_right_single (cs) q j i ((cs).wordProd l) he.symm hq).symm

include hodd in
theorem maximal_word_square_generator (l : List T) (hl : (cs).IsReduced l)
    (hmax : ∀ v : H, (cs).length v ≤ (cs).length ((cs).wordProd l)) (i : T) :
    word g l ^ 2 * g i = g i * word g l ^ 2 := by
  obtain ⟨j, hij, hji⟩ := CarterGammaLongestSimpleConjugationR26.maximal_simple_conjugate
    C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen ((cs).wordProd l) hmax i
  have hi := word_mul_generator C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen R q hodd l hl i j hij
  have hj := word_mul_generator C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen R q hodd l hl j i hji
  calc
    word g l ^ 2 * g i = word g l * (word g l * g i) := by simp only [pow_two, mul_assoc]
    _ = word g l * (g j * word g l) := by rw [hi]
    _ = (word g l * g j) * word g l := (mul_assoc _ _ _).symm
    _ = (g i * word g l) * word g l := by rw [hj]
    _ = g i * word g l ^ 2 := by simp only [pow_two, mul_assoc]

include hodd in
theorem maximal_word_square_central (l : List T) (hl : (cs).IsReduced l)
    (hmax : ∀ v : H, (cs).length v ≤ (cs).length ((cs).wordProd l)) (x : HQ) :
    word g l ^ 2 * x = x * word g l ^ 2 := by
  apply generator_induction R M q (P := fun x => word g l ^ 2 * x = x * word g l ^ 2)
  · intro r
    exact (_root_.Algebra.commutes r (word g l ^ 2)).symm
  · exact maximal_word_square_generator C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen R q hodd l hl hmax
  · intro x y hx hy
    simp only [mul_add, add_mul, hx, hy]
  · intro x y hx hy
    calc
      word g l ^ 2 * (x * y) = (word g l ^ 2 * x) * y := (mul_assoc _ _ _).symm
      _ = (x * word g l ^ 2) * y := by rw [hx]
      _ = x * (word g l ^ 2 * y) := mul_assoc _ _ _
      _ = x * (y * word g l ^ 2) := by rw [hy]
      _ = (x * y) * word g l ^ 2 := (mul_assoc _ _ _).symm

end Feit.CarterGammaLongestHeckeCentralR26
