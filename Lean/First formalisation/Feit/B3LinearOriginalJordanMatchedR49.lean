import Feit.B3LinearOriginalSixMatchedR49
import Feit.B3LinearOriginalJordanSixR48

/-! Original linear B3 Jordan-to-Spin conclusion for the q=1 mod4 branch.
The three original D characters are identified by their exact GM1,2,1
pairings with the same induction. Their restricted constituents are derived
to be exactly the six sign ranges. Every literal Spin inflation is then
realized on its FULL character stabilizer using the native six source caller.
No six-character census, extension, field or matched outcome is supplied. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalJordanMatchedR49
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open B3LinearOriginalInducedResponseR48 B3LinearOriginalShapeSourceR48
open B3LinearOriginalUpperSourceR48 B3LinearOriginalRationalSignMatchedR48
open B3LinearOriginalSixStabilizersR48 B3LinearOriginalSixUppersR48
open B3LinearOriginalQuadraticSignMatchedR48 B3LinearOriginalSixFieldCasesR48
open B3LinearOriginalSixMatchedR49
open scoped BigOperators Classical
variable {G N E D V0 : Type} [Group G] [Fintype G] [Group N] [Fintype N]
  [Group E] [Finite E] [Group D] [Group V0]
  (phi : MulAut G) (cover : E →* Ambient phi) (L : Subgroup E) [L.Normal]
  (hLN : L ≤ (normal phi).comap cover)
  (hsurj : Function.Surjective (MatchedSurjectivePullback.normalMap cover L (normal phi) hLN))
  (spin : N ≃* L) (p0 f : ℕ)
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ)=(c : ℂ))

local instance originalSpaceAddCommGroup : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalSpaceModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))
variable (p : Fin 3 → IntertwiningMap (original B beta) (original B beta))
  (hp : ∀ k, IsIdempotentElem (p k))
local instance selectedAddCommGroup (k : Fin 3) : AddCommGroup ↥(p k).range.toSubmodule :=
  Submodule.addCommGroup (p k).range.toSubmodule
local instance selectedModule (k : Fin 3) : Module ℂ ↥(p k).range.toSubmodule :=
  Submodule.module (p k).range.toSubmodule

variable (AC nC TabC : Fin 3 → Type) [∀ k, Ring (AC k)] [∀ k, Algebra ℂ (AC k)]
  [∀ k, Fintype (nC k)] [∀ k, DecidableEq (nC k)]
  (S : ∀ k, RawShape (A:=AC k) (n:=nC k) (Tab:=TabC k)
    (p k).range.toRepresentation k (((p0^f : ℕ) : ℝ) : ℂ))
  (AK nK TabK : Fin 3 × Bool → Type*)
  [∀ l, Ring (AK l)] [∀ l, Algebra (coefficientField (p0^f) l.1) (AK l)]
  [∀ l, Fintype (nK l)] [∀ l, DecidableEq (nK l)]
  (U : ∀ l : Fin 3 × Bool, RawUpperSource (A:=AK l) (n:=nK l) (Tab:=TabK l)
    B beta hbeta (coefficientField (p0^f) l.1) (p l.1) (hp l.1)
    (RawShape.localProjector (V:=↥(p l.1).range.toSubmodule)
      (rho:=(p l.1).range.toRepresentation) (S l.1) l.2) phi)
  (deltaG : MulAut G) (T : ∀ k, ActorSource (S k) phi deltaG)
  (phiN deltaN : MulAut N)
  (hphi : ∀ n, originalProjection phi cover L hLN spin (phiN n)=
    phi (originalProjection phi cover L hLN spin n))
  (hdelta : ∀ n, originalProjection phi cover L hLN spin (deltaN n)=
    deltaG (originalProjection phi cover L hLN spin n))
  (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phiN deltaN)
  (R : RationalLowerSource phi phiN (originalProjection phi cover L hLN spin) B beta)
  (Qlower : coefficientField (p0^f) 1≠⊥ → QuadraticLowerSource (D:=D) (V0:=V0) phi phiN L spin p0)

variable {GD VD : Type} [Group GD] [Finite GD]
  [AddCommGroup VD] [Module ℂ VD] [FiniteDimensional ℂ VD]
  (inducedD : Representation ℂ GD VD) (inc : G →* GD) (J : Fin 3 → Irr GD)
  (hGM : ∀ chi : Irr GD, characterInnerProduct (chi : GD → ℂ) inducedD.character =
    ∑ i : Fin 3, if J i=chi then (B3LinearOriginalJordanSupportR48.multiplicity i : ℂ) else 0)
  (restrictionEquiv : Representation.Equiv (inducedD.comp inc) (original B beta))
  (hshape : ∑ k : Fin 3, p k=1)

include hsurj U T hphi hdelta hform R Qlower hGM restrictionEquiv hshape in
theorem original_spin_jordan_matched (chi : Irr N)
    (hchi : ∃ chiG : Irr G, (∃ i : Fin 3, Irr.LiesAbove inc chiG (J i)) ∧
      ∀ n : N, chi n=chiG (originalProjection phi cover L hLN spin n)) :
    ∃ P : CyclotomicMatchedPairRealization N chi.realization chi.realization.automorphismStabilizer,
      P.pair.alpha.field=⊥ ∨ P.pair.alpha.field=cyclotomicField (4*p0) := by
  obtain ⟨chiG,hJG,htrace⟩ := hchi
  have hmem : chiG ∈ Set.range
      (B3LinearOriginalSixFamilyR48.character (original B beta) p hp AC nC TabC
        ((p0^f : ℕ) : ℝ) S) := by
    rw [← B3LinearOriginalJordanSixR48.original_jordan_restriction_support inducedD inc J hGM
      (original B beta) restrictionEquiv p hp AC nC TabC ((p0^f : ℕ) : ℝ) S hshape]
    exact hJG
  obtain ⟨l,hl⟩ := hmem
  obtain ⟨Q,hfield⟩ := original_six_matched phi cover L hLN hsurj spin p0 f B beta hbeta
    p hp AC nC TabC S AK nK TabK U deltaG T phiN deltaN hphi hdelta hform R Qlower l
  let theta := originalSpinCharacter phi cover L hLN hsurj spin p0 f B beta p hp AC nC TabC S l
  have ht : chi.realization.character=theta.character := by
    funext n
    calc
      chi.realization.character n=chi n := congrFun (Irr.realization_character chi) n
      _=chiG (originalProjection phi cover L hLN spin n) := htrace n
      _=B3LinearOriginalSixFamilyR48.character (original B beta) p hp AC nC TabC
          ((p0^f : ℕ) : ℝ) S l (originalProjection phi cover L hLN spin n) :=
        congrArg (fun c : Irr G => c (originalProjection phi cover L hLN spin n)) hl.symm
      _=(signCharacter B beta (p l.1) (hp l.1) l.1 (((p0^f : ℕ) : ℝ) : ℂ)
          (S l.1) l.2).character (originalProjection phi cover L hLN spin n) :=
        (signCharacter_value B beta (p l.1) (hp l.1) l.1 (((p0^f : ℕ) : ℝ) : ℂ)
          (S l.1) l.2 (originalProjection phi cover L hLN spin n)).symm
      _=theta.character n := rfl
  have hs : characterStabilizer (Irr.ofOrdinary theta)=chi.realization.automorphismStabilizer := by
    ext a
    change (∀ n, theta.character (a n)=theta.character n) ↔
      (∀ n, chi.realization.character (a n)=chi.realization.character n)
    rw [ht]
  let P := Q.pair.realizationOfUpperTrace chi.realization chi.realization.automorphismStabilizer
    Q.normalEquiv
    (fun n => (Q.upper_affords_prescribed n).trans (congrFun ht (Q.normalEquiv n)).symm)
    (Q.action_image.trans hs)
  refine ⟨P,?_⟩
  change Q.pair.alpha.field=⊥ ∨ Q.pair.alpha.field=cyclotomicField (4*p0)
  by_cases hK : coefficientField (p0^f) l.1=⊥
  · exact Or.inl (by simpa only [if_pos hK] using hfield)
  · exact Or.inr (by simpa only [if_neg hK] using hfield)

set_option pp.maxSteps 20000 in
#check original_spin_jordan_matched
end Feit.B3LinearOriginalJordanMatchedR49
