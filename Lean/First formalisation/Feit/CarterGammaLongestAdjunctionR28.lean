import Feit.CarterCanonicalWallAdjunctionR28
import Feit.CarterGammaLongestHeckeCentralR26

/-! The SAME original normalized longest word is self-adjoint. Individual wall
adjunction reverses the word; the existing faithful Hecke coordinates identify
the reversed reduced word using the actual longest involution. The original
Xi form and evaluator are retained, without supplying an induced adjoint. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaLongestAdjunctionR28
open Representation CoxeterHeckePresentationR2

private theorem word_adjoint {B E : Type*} [AddCommGroup E] [Module ℂ E]
    (pair : E → E → ℂ) (A : B → Module.End ℂ E)
    (hA : ∀ i f g, pair (A i f) g = pair f (A i g)) (l : List B) :
    ∀ f g, pair (word A l f) g = pair f (word A l.reverse g) := by
  induction l with
  | nil => intro f g; rfl
  | cons i l ih =>
    intro f g
    change pair (A i (word A l f)) g = _
    calc
      _ = pair (word A l f) (A i g) := hA i _ _
      _ = pair f (word A l.reverse (A i g)) := ih _ _
      _ = _ := by
        simp only [List.reverse_cons, word, List.map_append, List.prod_append,
          List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          Module.End.mul_apply]

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterGammaWordMinimumR17
open CarterGammaCoxeterSystemR18 InvolutionWordLengthR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open CarterGammaHeckeBasisR25 CarterGammaHeckeRegularBraidR25
open CarterCanonicalSourceNormalizationInputR28 CyclicLiftQuotientR14
open CyclicLiftSourceTransportR14 CarterExtensionOffGammaRawNormR25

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
  (hextreme : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
  (hgen : ∀ q ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T q)

local notation "W" => generated (simple C hBN hroot hgeo longest J rho T hT)
local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C hBN hroot hgeo longest J rho T hT hlin
local notation "cs" => system C hBN hroot hgeo longest J hJ rho T hT hlin hextreme hgen

/-- The reversed maximal reduced word is equal in the SAME presented algebra. -/
theorem maximal_word_reverse_eq (q : T → ℂ)
    (hodd : ∀ i j, ¬Even (M i j) → q i = q j)
    (l : List T) (hl : (cs).IsReduced l)
    (hmax : ∀ w : W, (cs).length w ≤ (cs).length ((cs).wordProd l)) :
    word (generator ℂ M q) l.reverse = word (generator ℂ M q) l := by
  have hsquare := CarterGammaLongestSimpleConjugationR26.maximal_square
    C hBN hroot hgeo longest J hJ rho T hT hlin hextreme hgen ((cs).wordProd l) hmax
  have hinv : ((cs).wordProd l)⁻¹ = (cs).wordProd l :=
    inv_eq_of_mul_eq_one_right hsquare
  apply (coordinateEquiv C hBN hroot hgeo longest J hJ rho T hT hlin
    hextreme hgen ℂ q hodd).injective
  change regularAction C hBN hroot hgeo longest J hJ rho T hT hlin
      hextreme hgen ℂ q hodd (word (generator ℂ M q) l.reverse) (Finsupp.single 1 1) =
    regularAction C hBN hroot hgeo longest J hJ rho T hT hlin
      hextreme hgen ℂ q hodd (word (generator ℂ M q) l) (Finsupp.single 1 1)
  rw [regularAction_word, regularAction_word,
    left_word_one (cs) q l.reverse hl.reverse, left_word_one (cs) q l hl,
    (cs).wordProd_reverse, hinv]

variable (phi : MulAut G) (n : G)
  (Xi : Representation ℂ (carrier phi (C.levi J) n) (Fin d → ℂ))
  (hext : ∀ a : C.levi J, Xi (lowerHom phi (C.levi J) n a) = rho a)

local notation "R" => CarterOriginalCommutantInterfaceR25.action
  C (standardGeometry C hgeo) J hJ rho
local notation "CP" => standardInducedSpace C (standardGeometry C hgeo) J hJ rho
local notation "pair" => extensionPair C (standardGeometry C hgeo) J hJ rho phi n Xi hext

/-- The literal longest word in the prescribed A_i is self-adjoint for Xi. -/
theorem longest_extension_adjoint (A : T → IntertwiningMap R R) (param : T → ℚ)
    (S : T → (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (alpha : T → ℝ)
    (hNorm : CanonicalWallNormalization C hBN hroot hgeo longest J hJ rho
      phi n Xi T hT A param S alpha)
    (q : T → ℂ) (hodd : ∀ i j, ¬Even (M i j) → q i = q j)
    (Psi : CoxeterHeckePresentationR2.Algebra ℂ M q →ₐ[ℂ] IntertwiningMap R R)
    (hPsi : ∀ i, Psi (generator ℂ M q i) = A i)
    (l : List T) (hl : (cs).IsReduced l)
    (hmax : ∀ w : W, (cs).length w ≤ (cs).length ((cs).wordProd l)) (f g : CP) :
    pair (word (fun i => (A i).toLinearMap) l f) g =
      pair f (word (fun i => (A i).toLinearMap) l g) := by
  have hword (w : List T) : Psi (word (generator ℂ M q) w) = word A w := by
    simp only [word, map_list_prod, List.map_map, Function.comp_def, hPsi]
  have hrev : word A l.reverse = word A l := by
    have hh := congrArg Psi (maximal_word_reverse_eq C hBN hroot hgeo longest
      J hJ rho T hT hlin hextreme hgen q hodd l hl hmax)
    simpa only [hword] using hh
  let forget : IntertwiningMap R R →* Module.End ℂ CP :=
    { toFun := fun a => a.toLinearMap
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hlinear : word (fun i => (A i).toLinearMap) l.reverse =
      word (fun i => (A i).toLinearMap) l := by
    have hforgetword (w : List T) : forget (word A w) =
        word (fun i => (A i).toLinearMap) w := by
      simp only [word, map_list_prod, List.map_map, Function.comp_def]
      rfl
    have hh := congrArg forget hrev
    rw [hforgetword, hforgetword] at hh
    exact hh
  have hwall : ∀ i (f g : CP), pair ((A i).toLinearMap f) g =
      pair f ((A i).toLinearMap g) := by
    intro i f g
    exact CarterCanonicalWallAdjunctionR28.wall_extension_adjoint C hBN hroot hgeo
      longest J hJ rho phi n Xi hext T hT A param S alpha hNorm i f g
  have hh := word_adjoint pair (fun i => (A i).toLinearMap) hwall l f g
  rw [hlinear] at hh
  exact hh

end Feit.CarterGammaLongestAdjunctionR28
