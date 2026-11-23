import Feit.B3LinearOriginalRationalSignFieldZeroR49
import Feit.B3LinearOriginalQuadraticSignFieldR49
import Feit.B3LinearOriginalSixFieldCasesR48

/-! One common original Spin projection, six literal signed characters and
one family of raw upper sources. The rational/nonrational field split selects
the retained Borel or C4 x Cp lower construction. Both branches build the
matched realization internally on the SAME original character and full actor.
The raw lower-source records contain only structural/source data, never a
character, extension, matched pair or desired field outcome. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalSixMatchedR49
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open B3LinearOriginalInducedResponseR48 B3LinearOriginalShapeSourceR48
open B3LinearOriginalUpperSourceR48 B3LinearOriginalRationalSignMatchedR48
open B3LinearOriginalSixStabilizersR48 B3LinearOriginalSixUppersR48
open B3LinearOriginalQuadraticSignMatchedR48 B3LinearOriginalSixFieldCasesR48
open CentralInflationGeometryR11 (innerMap)
open scoped Classical
universe u

section LowerSources
variable {G N : Type u} [Group G] [Fintype G] [Group N] [Fintype N]
  (phi : MulAut G) (phiN : MulAut N) (project : N →* G)
  (B : Subgroup G) (beta : B →* ℂˣ)
structure RationalLowerSource where
  stable : ∀ (o : Subgroup.zpowers phi) b, b∈B → o.val b∈B
  beta_fixed : ∀ (o : Subgroup.zpowers phi) (b : B),
    beta ⟨o.val b,stable o b b.property⟩=beta b
  proper : B<⊤
  C : Subgroup (MulAut N)
  contains_inner : ∀ z : N, MulAut.conj z∈C
  ambient : Ambient phi ≃* C
  inner_square : ∀ z : N, ambient.symm (innerMap C contains_inner z)=SemidirectProduct.inl (project z)
  actor_range : (CyclicLiftSourceTransportR14.action phiN).range=C
  brauer_ambient : BrauerRealisationInput (Ambient phi)
  brauer_actor : BrauerRealisationInput C
  brauer_subgroups : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H
  brauer_actor_subgroups : ∀ H : Subgroup C, BrauerRealisationInput H

variable {E D V0 : Type u} [Group E] [Finite E] [Group D] [Group V0]
  (L : Subgroup E) (spin : N ≃* L) (p0 : ℕ)
structure QuadraticLowerSource where
  centre : Subgroup.center G=⊥
  outer : ∀ a : Subgroup.zpowers phi, a.val∈(MulAut.conj : G →* MulAut G).range → a=1
  d : D
  v : V0
  prime : p0.Prime
  odd : Odd p0
  order_d : orderOf d=4
  order_v : orderOf v=p0
  embedding : Subgroup.zpowers d × Subgroup.zpowers v →* normal phi
  injective : Function.Injective embedding
  fixed : ∀ x, Commute (generatorElement phi) (embedding x : Ambient phi)
  noncommutative : ¬ IsMulCommutative (normal phi)
  gauss : letI : NeZero p0 := ⟨prime.ne_zero⟩;
    let b : ℂ := (2 : ℂ)⁻¹ * ((Finset.Icc 1 (p0-1)).sum
      (fun k => ((CanonicalCyclicExtension.primitiveRoot p0 : cyclotomicClosure) : ℂ)^(k^2)))
    2*b+1=(Real.sqrt p0 : ℂ) ∨ 2*b+1=Complex.I*(Real.sqrt p0 : ℂ)
  brauer : BrauerRealisationInput (Ambient phi)
  fieldLift : E
  generate : L ⊔ Subgroup.zpowers fieldLift=⊤
  lift_square : ∀ n : N, (spin (phiN n) : E)=fieldLift*(spin n : E)*fieldLift⁻¹
end LowerSources

variable {G N E D V0 : Type u} [Group G] [Fintype G] [Group N] [Fintype N]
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

variable (AC nC TabC : Fin 3 → Type*) [∀ k, Ring (AC k)] [∀ k, Algebra ℂ (AC k)]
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

def originalSpinCharacter (l : Fin 3 × Bool) : OrdinaryIrreducibleCharacter N :=
  (signCharacter B beta (p l.1) (hp l.1) l.1 (((p0^f : ℕ) : ℝ) : ℂ) (S l.1) l.2).pullback
    (originalProjection phi cover L hLN spin)
    (originalProjection_surjective phi cover L hLN hsurj spin)

include U T hphi hdelta hform R Qlower in
theorem original_six_matched (l : Fin 3 × Bool) :
    ∃ P : CyclotomicMatchedPairRealization N
      (originalSpinCharacter phi cover L hLN hsurj spin p0 f B beta p hp AC nC TabC S l)
      (characterStabilizer (Irr.ofOrdinary
        (originalSpinCharacter phi cover L hLN hsurj spin p0 f B beta p hp AC nC TabC S l))),
      P.pair.alpha.field = if coefficientField (p0^f) l.1=⊥ then ⊥ else cyclotomicField (4*p0) := by
  classical
  by_cases hK : coefficientField (p0^f) l.1=⊥
  · obtain ⟨P,hfield,_⟩ :=
      B3LinearOriginalRationalSignFieldZeroR49.original_rational_sign_from_field_zero
        (coefficientField (p0^f) l.1) B beta hbeta (p l.1) (hp l.1) l.1
        (((p0^f : ℕ) : ℝ) : ℂ) (S l.1) l.2 phi (U l)
        R.stable R.beta_fixed R.proper R.C R.contains_inner R.ambient
        (originalProjection phi cover L hLN spin)
        (originalProjection_surjective phi cover L hLN hsurj spin)
        R.inner_square R.brauer_ambient R.brauer_actor R.brauer_subgroups R.brauer_actor_subgroups
        deltaG (T l.1) phiN deltaN hphi hdelta hform R.actor_range hK
    exact ⟨P,by simpa only [if_pos hK] using hfield⟩
  · have hk : l.1=1 := (nonrational_requires_odd_hook p0 f l.1 hK).1
    have h1 : coefficientField (p0^f) 1≠⊥ := by simpa only [hk] using hK
    let Qd := Qlower h1
    have hKF : coefficientField (p0^f) l.1=
        IntermediateField.adjoin ℚ {((Real.sqrt ((p0 : ℝ)^f) : ℝ) : ℂ)} := by
      simp only [coefficientField,hk,ite_true,Nat.cast_pow]
    obtain ⟨P,hfield,_⟩ :=
      B3LinearOriginalQuadraticSignFieldR49.original_quadratic_sign_from_field
        phi cover L hLN hsurj spin p0 f (coefficientField (p0^f) l.1)
        B beta hbeta (p l.1) (hp l.1) l.1 (((p0^f : ℕ) : ℝ) : ℂ) (S l.1) l.2 (U l)
        deltaG (T l.1) Qd.centre Qd.outer Qd.d Qd.v Qd.prime Qd.odd Qd.order_d Qd.order_v
        Qd.embedding Qd.injective Qd.fixed Qd.noncommutative Qd.gauss Qd.brauer Qd.fieldLift
        phiN deltaN Qd.generate Qd.lift_square hform hdelta hKF
    exact ⟨P,by simpa only [if_neg hK] using hfield⟩

set_option pp.maxSteps 20000 in
#check RationalLowerSource
set_option pp.maxSteps 20000 in
#check QuadraticLowerSource
set_option pp.maxSteps 20000 in
#check originalSpinCharacter
set_option pp.maxSteps 20000 in
#check original_six_matched

end Feit.B3LinearOriginalSixMatchedR49
