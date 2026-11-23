import Feit.B3LinearOriginalRationalSignFullR48

/-! Reuse the original rational full-actor conclusion when the SAME chosen
coefficient field K is proved equal to the rational bottom field. Dependent
substitution keeps the exact raw upper source and original signed character;
no rational model, upper character or matched outcome is supplied anew. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalRationalSignFieldZeroR49
open Representation CyclicAutomorphismAmbient B3LinearOriginalInducedResponseR48
open B3LinearOriginalShapeSourceR48 B3LinearOriginalUpperSourceR48
open B3LinearOriginalRationalSignMatchedR48 B3LinearOriginalSignActionsR48
open B3LinearOriginalSixStabilizersR48
open CentralInflationGeometryR11 (innerMap innerSubgroup)
universe u
variable (K : IntermediateField ℚ ℂ)
variable {G N : Type u} [Group G] [Fintype G] [Group N] [Fintype N]
  {A n Tab AC nC TabC : Type*} [Ring A] [Algebra K A]
  [Fintype n] [DecidableEq n] [Ring AC] [Algebra ℂ AC]
  [Fintype nC] [DecidableEq nC]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ) = (c : ℂ))

local instance originalSpaceAddCommGroup : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalSpaceModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))

variable (p : IntertwiningMap (original B beta) (original B beta))
  (hp : IsIdempotentElem p)

local instance selectedAddCommGroup : AddCommGroup ↥p.range.toSubmodule :=
  Submodule.addCommGroup p.range.toSubmodule
local instance selectedModule : Module ℂ ↥p.range.toSubmodule :=
  Submodule.module p.range.toSubmodule

variable (shape : Fin 3) (q : ℂ)
  (S : RawShape (A:=AC) (n:=nC) (Tab:=TabC) p.range.toRepresentation shape q)
  (sign : Bool)

variable (phi : MulAut G)
  (U : RawUpperSource (A:=A) (n:=n) (Tab:=Tab) B beta hbeta K p hp
    (S.localProjector sign) phi)
  (hB : ∀ (o : Subgroup.zpowers phi) b, b ∈ B → o.val b ∈ B)
  (hbetaInv : ∀ (o : Subgroup.zpowers phi) (b : B),
    beta ⟨o.val b, hB o b b.property⟩ = beta b)
  (hproper : B < ⊤)
  (C : Subgroup (MulAut N)) (hC : ∀ z : N, MulAut.conj z ∈ C)
  (e : Ambient phi ≃* C) (project : N →* G)
  (hproject : Function.Surjective project)
  (hinner : ∀ z : N, e.symm (innerMap C hC z) = SemidirectProduct.inl (project z))
  (hA : BrauerRealisationInput (Ambient phi))
  (hCC : BrauerRealisationInput C)
  (hSub : ∀ T : Subgroup (Ambient phi), BrauerRealisationInput T)
  (hCSub : ∀ T : Subgroup C, BrauerRealisationInput T)


variable (deltaG : MulAut G) (T : ActorSource S phi deltaG)
  (phiN deltaN : MulAut N)
  (hphi : ∀ n, project (phiN n)=phi (project n))
  (hdelta : ∀ n, project (deltaN n)=deltaG (project n))
  (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phiN deltaN)
  (hCimage : (CyclicLiftSourceTransportR14.action phiN).range=C)

include U hB hbetaInv hproper hinner hA hCC hSub hCSub T hphi hdelta hform hCimage in
theorem original_rational_sign_from_field_zero (hK : K = ⊥) :
    let rhoN := (signCharacter B beta p hp shape q S sign).pullback project hproject
    ∃ P : CyclotomicMatchedPairRealization N rhoN (characterStabilizer (Irr.ofOrdinary rhoN)),
      P.pair.alpha.field=⊥ ∧ P.pair.alpha.degree=1 := by
  subst K
  exact B3LinearOriginalRationalSignFullR48.original_rational_sign_full_stabilizer
    B beta hbeta p hp shape q S sign phi U hB hbetaInv hproper C hC e project hproject
    hinner hA hCC hSub hCSub deltaG T phiN deltaN hphi hdelta hform hCimage

end Feit.B3LinearOriginalRationalSignFieldZeroR49
