import Feit.B3LinearOriginalQuadraticSignMatchedR48

/-! Exact coefficient-field transport into the native quadratic original-sign
construction. The field is an external index, so the SAME six-family upper
source can be used after its prescribed field is identified with Q(sqrt(p^f)). -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalQuadraticSignFieldR49
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open B3LinearOriginalInducedResponseR48 B3LinearOriginalShapeSourceR48
open B3LinearOriginalRationalSignMatchedR48 B3LinearOriginalUpperSourceR48
open B3LinearOriginalSixStabilizersR48 B3LinearOriginalSignActionsR48
open B3LinearOriginalQuadraticSignMatchedR48
universe u
variable {G N E : Type u} [Group G] [Fintype G] [Group N] [Fintype N]
  [Group E] [Finite E] {D V0 : Type*} [Group D] [Group V0]
  (phi : MulAut G) (cover : E →* Ambient phi) (L : Subgroup E) [L.Normal]
  (hLN : L ≤ (normal phi).comap cover)
  (hsurj : Function.Surjective (MatchedSurjectivePullback.normalMap cover L (normal phi) hLN))
  (spin : N ≃* L)

variable {AC nC TabC AK nK TabK : Type*} [Ring AC] [Algebra ℂ AC]
  [Fintype nC] [DecidableEq nC]
  (p0 f : ℕ) (K : IntermediateField ℚ ℂ) [Ring AK]
  [Algebra (K) AK]
  [Fintype nK] [DecidableEq nK]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ)=(c : ℂ))

local instance originalSpaceAddCommGroup : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalSpaceModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))
variable (p : IntertwiningMap (original B beta) (original B beta)) (hp : IsIdempotentElem p)
local instance selectedAddCommGroup : AddCommGroup ↥p.range.toSubmodule :=
  Submodule.addCommGroup p.range.toSubmodule
local instance selectedModule : Module ℂ ↥p.range.toSubmodule :=
  Submodule.module p.range.toSubmodule
variable (shape : Fin 3) (q : ℂ)
  (S : RawShape (A:=AC) (n:=nC) (Tab:=TabC) p.range.toRepresentation shape q)
  (sign : Bool)
  (Ksource : RawUpperSource (A:=AK) (n:=nK) (Tab:=TabK) B beta hbeta
    (K) p hp
    (S.localProjector sign) phi)
  (deltaG : MulAut G) (T : ActorSource S phi deltaG)
  (hZ : Subgroup.center G=⊥)
  (houter : ∀ a : Subgroup.zpowers phi,
    a.val∈(MulAut.conj : G →* MulAut G).range → a=1)
  (d : D) (v : V0) (hprime : p0.Prime) (hodd : Odd p0)
  (hd : orderOf d=4) (hv : orderOf v=p0)
  (j : Subgroup.zpowers d × Subgroup.zpowers v →* normal phi)
  (hj : Function.Injective j)
  (hfixed : ∀ x, Commute (generatorElement phi) (j x : Ambient phi))
  (hnoncomm : ¬ IsMulCommutative (normal phi))
  (heval : letI : NeZero p0 := ⟨hprime.ne_zero⟩;
    let b : ℂ := (2 : ℂ)⁻¹ * ((Finset.Icc 1 (p0-1)).sum
      (fun k => ((CanonicalCyclicExtension.primitiveRoot p0 : cyclotomicClosure) : ℂ)^(k^2)))
    2*b+1=(Real.sqrt p0 : ℂ) ∨ 2*b+1=Complex.I*(Real.sqrt p0 : ℂ))
  (hA : BrauerRealisationInput (Ambient phi))
  (fieldLift : E) (phiN deltaN : MulAut N)
  (hgenerate : L ⊔ Subgroup.zpowers fieldLift=⊤)
  (hphiLift : ∀ n : N, (spin (phiN n) : E)=fieldLift*(spin n : E)*fieldLift⁻¹)
  (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phiN deltaN)
  (hdelta : ∀ n, originalProjection phi cover L hLN spin (deltaN n)=
    deltaG (originalProjection phi cover L hLN spin n))

include Ksource T hZ houter hprime hodd hd hv hj hfixed hnoncomm heval hA
  hgenerate hphiLift hform hdelta in
theorem original_quadratic_sign_from_field
    (hK : K=IntermediateField.adjoin ℚ {((Real.sqrt ((p0 : ℝ)^f) : ℝ) : ℂ)}) :
    let rhoN := (signCharacter B beta p hp shape q S sign).pullback
      (originalProjection phi cover L hLN spin)
      (originalProjection_surjective phi cover L hLN hsurj spin)
    ∃ Q : CyclotomicMatchedPairRealization N rhoN (characterStabilizer (Irr.ofOrdinary rhoN)),
      Q.pair.alpha.field=cyclotomicField (4*p0) ∧ Q.pair.lowerDimension=1 := by
  subst K
  exact original_quadratic_sign_matched phi cover L hLN hsurj spin p0 f B beta hbeta
    p hp shape q S sign Ksource deltaG T hZ houter d v hprime hodd hd hv j hj hfixed
    hnoncomm heval hA fieldLift phiN deltaN hgenerate hphiLift hform hdelta

end Feit.B3LinearOriginalQuadraticSignFieldR49
