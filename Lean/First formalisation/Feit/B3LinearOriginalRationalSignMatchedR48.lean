import Feit.B3LinearOriginalUpperSourceR48
import Feit.B3LinearOriginalRationalMatchedR48

/-! The same original rational sign gives the rational matched relation.
Its upper character is constructed internally from the exact K=Q raw source;
its restriction and field bound are outputs. The ordinary normal character
is the literal global sign range, transported to the top subgroup. The source
supplies only the original Borel stability/line, properness, structural natural
actor recognition and actual surjective Spin projection. The original character
is constructed by inflation of the same global sign; no character trace input is supplied.
The inner-image equality and upper trace on the prescribed group are derived.
The later same-family stabilizer calculation identifies the chosen actor C. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalRationalSignMatchedR48
open Representation B3LinearOriginalInducedResponseR48
open B3LinearOriginalGlobalSignRangesR48 B3LinearOriginalShapeSourceR48
open B3LinearOriginalUpperSourceR48
open CyclicAutomorphismAmbient
open E6LiteralNormalRestrictionR44 (embedded)
open CentralInflationGeometryR11 (innerMap innerSubgroup)

universe u
local notation "Qfield" => (⊥ : IntermediateField ℚ ℂ)
variable {G N : Type u} [Group G] [Fintype G] [Group N] [Finite N]
  {A n Tab AC nC TabC : Type*} [Ring A] [Algebra Qfield A]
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

def signCharacter : OrdinaryIrreducibleCharacter G := by
  letI : IsIrreducible (S.localProjector sign).range.toRepresentation := S.local_irreducible sign
  exact OrdinaryIrreducibleCharacter.ofRepresentation
    (globalProjector (original B beta) p hp (S.localProjector sign)).range.toRepresentation
    (originalRange_irreducible (original B beta) p hp (S.localProjector sign))

theorem signCharacter_value (g : G) :
    (signCharacter B beta p hp shape q S sign).character g =
      (globalProjector (original B beta) p hp (S.localProjector sign)).range.toRepresentation.character g :=
  congrFun (OrdinaryIrreducibleCharacter.ofRepresentation_character _ _) g

variable (phi : MulAut G)
  (U : RawUpperSource (A:=A) (n:=n) (Tab:=Tab) B beta hbeta Qfield p hp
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

include U hB hbetaInv hproper hinner hA hCC hSub hCSub in
theorem original_rational_sign_matched :
    ∃ P : CyclotomicMatchedPairRealization N
      ((signCharacter B beta p hp shape q S sign).pullback project hproject) C,
      P.pair.alpha.field = ⊥ ∧ P.pair.alpha.degree = 1 := by
  obtain ⟨X, hXfield, hX⟩ := U.exists_upper (S.local_idempotent sign)
  let rhoG := signCharacter B beta p hp shape q S sign
  let rhoN := rhoG.pullback project hproject
  let rhoTop : OrdinaryIrreducibleCharacter (⊤ : Subgroup G) :=
    rhoG.pullbackOfEquiv Subgroup.topEquiv
  have hXtop (x : (⊤ : Subgroup G)) :
      Irr.ofOrdinary X (SemidirectProduct.inl (x : G)) = rhoTop.character x := by
    change X.character (SemidirectProduct.inl (x : G)) = rhoG.character (x : G)
    exact (hX (x : G)).trans (signCharacter_value B beta p hp shape q S sign (x : G)).symm
  have hnormal : embedded (Subgroup.zpowers phi).subtype (⊤ : Subgroup G) = normal phi := by
    change (⊤ : Subgroup G).map (SemidirectProduct.inl : G →* Ambient phi) =
      (SemidirectProduct.rightHom : Ambient phi →* Subgroup.zpowers phi).ker
    rw [← MonoidHom.range_eq_map, SemidirectProduct.range_inl_eq_ker_rightHom]
  letI : (embedded (Subgroup.zpowers phi).subtype (⊤ : Subgroup G)).Normal :=
    hnormal.symm ▸ (inferInstance : (normal phi).Normal)
  have hS : (embedded (Subgroup.zpowers phi).subtype (⊤ : Subgroup G)).map e.toMonoidHom =
      innerSubgroup C hC := by
    ext c
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨g, _, rfl⟩ := hx
      obtain ⟨z, hz⟩ := hproject g
      refine ⟨z, ?_⟩
      apply e.symm.injective
      rw [hinner, hz]
      change SemidirectProduct.inl g = e.symm (e (SemidirectProduct.inl g))
      exact (e.symm_apply_apply _).symm
    · rintro ⟨z, rfl⟩
      refine ⟨SemidirectProduct.inl (project z), ⟨project z, Subgroup.mem_top _, rfl⟩, ?_⟩
      exact (congrArg e (hinner z)).symm.trans (e.apply_symm_apply _)
  have hchi (z : N) : Irr.ofOrdinary X (e.symm (innerMap C hC z)) = rhoN.character z := by
    change X.character (e.symm (innerMap C hC z)) = rhoG.character (project z)
    rw [hinner]
    exact (hX (project z)).trans (signCharacter_value B beta p hp shape q S sign (project z)).symm
  exact B3LinearOriginalRationalMatchedR48.original_rational_matched
    (Subgroup.zpowers phi).subtype B hB beta hbetaInv hbeta (⊤ : Subgroup G)
    (fun g => ⟨g, Subgroup.mem_top _, 1, B.one_mem, mul_one g⟩)
    (by simpa only [top_inf_eq] using hproper)
    (Irr.ofOrdinary X) rhoTop hXtop hXfield C hC e hS rhoN hchi hA hCC hSub hCSub

end Feit.B3LinearOriginalRationalSignMatchedR48
