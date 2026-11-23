import Feit.B3LinearOriginalSignActionsR48
import Feit.B3LinearOriginalQuadraticOrdinaryR48
import Feit.B3FaithfulSemidirectR44

/-! The same original quadratic sign has the full original Spin matched
relation. Its ordinary upper extension is built from the literal K model;
its normal character is the actual global sign range and its Spin character
is constructed by the exact cover projection. Raw normalizers derive diagonal
exclusion. The original C4 x Cp lower map, cover and field-lift squares remain
precise structural inputs; no upper, trace, field or matched outcome is input. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalQuadraticSignMatchedR48
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open B3LinearOriginalInducedResponseR48 B3LinearOriginalShapeSourceR48
open B3LinearOriginalRationalSignMatchedR48 B3LinearOriginalUpperSourceR48
open B3LinearOriginalSixStabilizersR48 B3LinearOriginalSignActionsR48
universe u

variable {G N E : Type u} [Group G] [Fintype G] [Group N] [Fintype N]
  [Group E] [Finite E] {D V0 : Type*} [Group D] [Group V0]
  (phi : MulAut G) (cover : E →* Ambient phi) (L : Subgroup E) [L.Normal]
  (hLN : L ≤ (normal phi).comap cover)
  (hsurj : Function.Surjective (MatchedSurjectivePullback.normalMap cover L (normal phi) hLN))
  (spin : N ≃* L)

def originalProjection : N →* G :=
  (normalEquiv phi).symm.toMonoidHom.comp
    ((MatchedSurjectivePullback.normalMap cover L (normal phi) hLN).comp spin.toMonoidHom)

include hsurj in
theorem originalProjection_surjective :
    Function.Surjective (originalProjection phi cover L hLN spin) :=
  (normalEquiv phi).symm.surjective.comp (hsurj.comp spin.surjective)

variable {AC nC TabC AK nK TabK : Type*} [Ring AC] [Algebra ℂ AC]
  [Fintype nC] [DecidableEq nC]
  (p0 f : ℕ) [Ring AK]
  [Algebra (IntermediateField.adjoin ℚ {((Real.sqrt ((p0 : ℝ)^f) : ℝ) : ℂ)}) AK]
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
    (IntermediateField.adjoin ℚ {((Real.sqrt ((p0 : ℝ)^f) : ℝ) : ℂ)}) p hp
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
theorem original_quadratic_sign_matched :
    let rhoN := (signCharacter B beta p hp shape q S sign).pullback
      (originalProjection phi cover L hLN spin)
      (originalProjection_surjective phi cover L hLN hsurj spin)
    ∃ Q : CyclotomicMatchedPairRealization N rhoN (characterStabilizer (Irr.ofOrdinary rhoN)),
      Q.pair.alpha.field=cyclotomicField (4*p0) ∧ Q.pair.lowerDimension=1 := by
  let project := originalProjection phi cover L hLN spin
  have hproject := originalProjection_surjective phi cover L hLN hsurj spin
  let rhoG := signCharacter B beta p hp shape q S sign
  let rhoM := rhoG.pullbackOfEquiv (normalEquiv phi).symm
  let rhoN := rhoG.pullback project hproject
  obtain ⟨X,hXfield,hX⟩ := Ksource.exists_upper (S.local_idempotent sign)
  have hXnormal (x : normal phi) : X.character (x : Ambient phi)=rhoM.character x := by
    obtain ⟨g,rfl⟩ := (normalEquiv phi).surjective x
    change X.character (SemidirectProduct.inl g)=rhoG.character ((normalEquiv phi).symm (normalEquiv phi g))
    rw [(normalEquiv phi).symm_apply_apply]
    exact (hX g).trans (signCharacter_value B beta p hp shape q S sign g).symm
  have hcentral : Subgroup.centralizer ((normal phi : Subgroup (Ambient phi)) : Set (Ambient phi))=⊥ := by
    have hZ1 : Subgroup.center G=Subgroup.zpowers (1 : G) := by simpa using hZ
    simpa using B3FaithfulSemidirectR44.centralizer_from_outer phi 1 hZ1 houter
  have hrho (n : N) : rhoN.character n = rhoM.character
      (MatchedSurjectivePullback.normalMap cover L (normal phi) hLN (spin n)) := rfl
  have hdiagonal : ¬ ∀ n, rhoN.character (deltaN n)=rhoN.character n := by
    intro hf
    apply (original_sign_actions B beta p hp shape q S sign phi deltaG T).2
    intro g
    obtain ⟨n,rfl⟩ := hproject g
    have hn := hf n
    change rhoG.character (project (deltaN n))=rhoG.character (project n) at hn
    rwa [hdelta] at hn
  obtain ⟨M,hM,hproper,Q,hlower,hfield,hdim,hmat,hlowdim⟩ :=
    B3LinearOriginalQuadraticOrdinaryR48.original_ordinary_upper_full_stabilizer
      (normal phi) (generatorElement phi) (B3FaithfulSemidirectR44.complement phi)
      hcentral d v p0 f hprime hodd hd hv j hj hfixed hnoncomm rhoM X hXnormal hA
      hXfield heval cover L hLN hsurj spin rhoN hrho fieldLift phiN deltaN
      hgenerate hphiLift hform hdiagonal
  exact ⟨Q,hfield,hlowdim⟩

end Feit.B3LinearOriginalQuadraticSignMatchedR48
