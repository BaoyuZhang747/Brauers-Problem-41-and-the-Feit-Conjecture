import Feit.CarterGammaHeckeRegularBraidR25
import Feit.CarterHeckeWordSpanningR18

/-! A basis of the literal unequal-parameter Hecke quotient on the SAME relative
Coxeter group. Reduced words are chosen before the coefficient ring and parameters.
The regular action and the existing span theorem give inverse coordinate maps. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaHeckeBasisR25
open CoxeterHeckePresentationR2 CarterGammaHeckeRegularOperatorsR25
open CarterGammaHeckeRegularBraidR25

section Choice
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

def reducedWord (w : W) : List B := Classical.choose (cs.exists_isReduced w)

theorem reducedWord_reduced (w : W) : cs.IsReduced (reducedWord cs w) :=
  (Classical.choose_spec (cs.exists_isReduced w)).1

theorem reducedWord_product (w : W) : cs.wordProd (reducedWord cs w) = w :=
  (Classical.choose_spec (cs.exists_isReduced w)).2.symm

end Choice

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

def basisValue (w : H) : HQ :=
  word (generator R M q) (reducedWord (cs) w)

local notation "values" => basisValue C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen R q

theorem span_basisValue : Submodule.span R (Set.range values) = ⊤ := by
  change HeckeReducedWordSpanningR18.reducedSpan R M q
    (simple C hBN hroot hgeo longest J rho T hT) (reducedWord (cs)) = ⊤
  apply CarterHeckeWordSpanningR18.span_reduced_eq_top
    C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen R q
  · intro w
    exact (system_wordProd C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen _).symm.trans
      (reducedWord_product (cs) w)
  · intro w
    exact (system_isReduced_iff C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen _).mp
      (reducedWord_reduced (cs) w)

def regularAction : HQ →ₐ[R] Module.End R (H →₀ R) :=
  evaluate R M q (left (cs) q)
    (by
      intro i
      apply LinearMap.ext
      intro v
      have hq := LinearMap.congr_fun (left_quadratic (cs) q i) v
      change left (cs) q i (left (cs) q i v) =
        (q i - 1) • left (cs) q i v + q i • v at hq
      change left (cs) q i (left (cs) q i v + v) -
        q i • (left (cs) q i v + v) = 0
      rw [map_add, hq, smul_add, sub_smul, one_smul]
      abel)
    (left_braid C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen q hodd)

local notation "act" => regularAction C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen R q hodd

theorem regularAction_generator (i : T) : act (generator R M q i) = left (cs) q i :=
  evaluate_generator R M q _ _ _ i

theorem regularAction_word (ω : List T) :
    act (word (generator R M q) ω) = word (left (cs) q) ω := by
  induction ω with
  | nil => simp only [word_nil, map_one]
  | cons i ω ih => rw [word_cons, map_mul, regularAction_generator, ih, word_cons]

def coefficients : HQ →ₗ[R] (H →₀ R) :=
  LinearMap.comp (LinearMap.applyₗ (R := R) (Finsupp.single 1 1))
    (AlgHom.toLinearMap (act))

local notation "coords" => coefficients C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen R q hodd

theorem coefficients_basisValue (w : H) : coords (values w) = Finsupp.single w 1 := by
  change act (word (generator R M q) (reducedWord (cs) w)) (Finsupp.single 1 1) = _
  rw [regularAction_word, left_word_one (cs) q _ (reducedWord_reduced (cs) w),
    reducedWord_product]

def synthesize : (H →₀ R) →ₗ[R] HQ := Finsupp.linearCombination R values

local notation "synth" => synthesize C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen R q

theorem synthesize_single (w : H) : synth (Finsupp.single w 1) = values w := by
  simp only [synthesize, Finsupp.linearCombination_single, one_smul]

theorem coefficients_comp_synthesize : LinearMap.comp (coords) (synth) = LinearMap.id := by
  apply (Finsupp.basisSingleOne : Module.Basis H R (H →₀ R)).ext
  intro w
  change coords (synth (Finsupp.single w 1)) = Finsupp.single w 1
  rw [synthesize_single, coefficients_basisValue]

theorem synthesize_comp_coefficients : LinearMap.comp (synth) (coords) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  change synth (coords x) = x
  have hx : x ∈ Submodule.span R (Set.range values) := by
    rw [span_basisValue]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    rw [coefficients_basisValue, synthesize_single]
  | zero => simp only [map_zero]
  | add x y hx hy ihx ihy => simp only [map_add, ihx, ihy]
  | smul a x hx ih => simp only [map_smul, ih]

def coordinateEquiv : HQ ≃ₗ[R] (H →₀ R) :=
  LinearEquiv.ofLinearMap coords synth
    (coefficients_comp_synthesize C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen R q hodd)
    (synthesize_comp_coefficients C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen R q hodd)

def basis : Module.Basis H R HQ :=
  Module.Basis.ofRepr
    (coordinateEquiv C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen R q hodd)

theorem basis_apply (w : H) :
    basis C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen R q hodd w = values w := by
  change synth (Finsupp.single w 1) = values w
  exact synthesize_single C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen R q w

end Feit.CarterGammaHeckeBasisR25
