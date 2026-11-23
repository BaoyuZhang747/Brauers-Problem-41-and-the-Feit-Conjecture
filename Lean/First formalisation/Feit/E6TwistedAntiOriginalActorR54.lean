import Feit.E6TwistedAntiMatchedR54
import Feit.E6TwistedOriginalAmbientR46

/-! Literal cyclic-ambient attachment for the corrected ANTI branch.
The raw lower record contains subgroup, normalizer, power, index and torus
character data only. Normal irreducibility and the full stabilizer are derived
from the SAME prescribed upper trace, using the retained R44/R46 construction.
The ordinary upper input is an intermediate supplied by the actual primitive
range construction; it is not a published model-existence premise. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedAntiOriginalActorR54
open CyclicNormCarrier CyclicAutomorphismAmbient E6TwistedOriginalAmbientR46

variable {G N : Type} [Group G] [Finite G] [Group N] [Finite N]
  [Group.IsPerfect N] (psi : MulAut G) (S : Subgroup G)

/-- Original geometry only: no lower extension, field, return or matched pair. -/
structure CorrectedLowerSource where
  T : Subgroup (Ambient psi)
  commT : IsMulCommutative T
  hD : normal psi = originalS psi S ⊔ T
  noncomm : ¬ IsMulCommutative (originalS psi S)
  n : Ambient psi
  hnD : n ∈ normal psi
  hn : n ∈ Subgroup.normalizer (T : Set (Ambient psi))
  hphi : SemidirectProduct.inr (generatorAut psi) ∈
    Subgroup.normalizer (T : Set (Ambient psi))
  commute : Commute n (SemidirectProduct.inr (generatorAut psi))
  square : n ^ 2 ∈ T
  beta : T →* ℂˣ
  betaSquare : beta ⟨n ^ 2, square⟩ = 1
  nInverts : ∀ t : T, ∀ ht : n * (t : Ambient psi) * n⁻¹ ∈ T,
    beta ⟨n * (t : Ambient psi) * n⁻¹, ht⟩ = (beta t)⁻¹
  phiInverts : ∀ t : T, ∀ ht :
      SemidirectProduct.inr (generatorAut psi) * (t : Ambient psi) *
        (SemidirectProduct.inr (generatorAut psi))⁻¹ ∈ T,
    beta ⟨SemidirectProduct.inr (generatorAut psi) * (t : Ambient psi) *
      (SemidirectProduct.inr (generatorAut psi))⁻¹, ht⟩ = (beta t)⁻¹
  oddIndex : Odd ((originalS psi S).comap T.subtype).index
  betaOrder : orderOf beta = 2 ∨ orderOf beta = 4

theorem generator_period_and_power (f : ℕ) (horder : orderOf psi = 2 * f) :
    period (normal psi) (SemidirectProduct.inr (generatorAut psi)) = 2 * f ∧
    (SemidirectProduct.inr (generatorAut psi) : Ambient psi) ^ (2 * f) = 1 := by
  constructor
  · exact (generator_order psi).trans horder
  · rw [← horder, ← map_pow]
    have hp : generatorAut psi ^ orderOf psi = 1 := by
      apply Subtype.ext
      exact pow_orderOf_eq_one psi
    rw [hp, map_one]

theorem embedded_range :
    (SemidirectProduct.inl.comp S.subtype : S →* Ambient psi).range = originalS psi S := by
  ext a
  constructor
  · rintro ⟨s, rfl⟩
    exact Subgroup.mem_map.mpr ⟨s, s.property, rfl⟩
  · intro ha
    obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.mp ha
    exact ⟨⟨s, hs⟩, rfl⟩

/-- Exact same-trace deduction from the retained original R46 actor argument. -/
theorem same_upper_actor_range
    (j : Ambient psi →* MulAut S) (hjsurj : Function.Surjective j)
    (hconj : ∀ a s, SemidirectProduct.inl ((j a s : S) : G) =
      a * SemidirectProduct.inl (s : G) * a⁻¹)
    (rho : OrdinaryIrreducibleCharacter S) (X : Irr (Ambient psi))
    (hXrho : ∀ s : S, X (SemidirectProduct.inl (s : G)) = rho.character s) :
    j.range = rho.automorphismStabilizer := by
  have hfixed : rho.automorphismStabilizer = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨g, rfl⟩ := hjsurj a
    intro s
    calc
      rho.character (j g s) = X (SemidirectProduct.inl ((j g s : S) : G)) := (hXrho _).symm
      _ = X (g * SemidirectProduct.inl (s : G) * g⁻¹) := congrArg X (hconj g s)
      _ = X (SemidirectProduct.inl (s : G)) := X.apply_conj _ g
      _ = rho.character s := hXrho s
  exact (MonoidHom.range_eq_top.mpr hjsurj).trans hfixed.symm

/-- The actual cyclic ambient receives the same upper trace, not an assumed
normal-restriction irreducibility or desired full-stabilizer equality. -/
theorem from_constructed_upper
    (R : CorrectedLowerSource psi S) (f : ℕ) (horder : orderOf psi = 2 * f)
    (chi : Irr G) (rho : OrdinaryIrreducibleCharacter S)
    (hRestriction : ∀ s : S, chi (s : G) = rho.character s)
    (pi : N →* S) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (chiN : OrdinaryIrreducibleCharacter N)
    (hInflate : ∀ n, chiN.character n = rho.character (pi n))
    (j : Ambient psi →* MulAut S) (hj : Function.Injective j)
    (hjsurj : Function.Surjective j)
    (hconj : ∀ a s, SemidirectProduct.inl ((j a s : S) : G) =
      a * SemidirectProduct.inl (s : G) * a⁻¹)
    (lift : Ambient psi →* MulAut N) (hlift : ∀ a n, pi (lift a n) = j a (pi n))
    (hA : BrauerRealisationInput (Ambient psi))
    (hSub : ∀ H : Subgroup (Ambient psi), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiN.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U)
    (X : Irr (Ambient psi)) (hX : ∀ g, X (SemidirectProduct.inl g) = chi g)
    (hXfield : X.field ≤ cyclotomicField (orderOf R.beta)) :
    ∃ Y : carrier R.T (R.n * SemidirectProduct.inr (generatorAut psi)) →* ℂˣ,
      (∀ t : R.T, Y (Subgroup.inclusion (le_carrier R.T
        (R.n * SemidirectProduct.inr (generatorAut psi))) t) = R.beta t) ∧
      Y (CyclicNormCarrier.generator R.T
        (R.n * SemidirectProduct.inr (generatorAut psi))) = 1 ∧
      ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
        P.pair.alpha.field = cyclotomicField (orderOf R.beta) ∧ P.pair.alpha.degree = 1 := by
  letI := R.commT
  letI : (originalS psi S).Normal := originalS_normal psi S j hconj
  let i : S →* Ambient psi := SemidirectProduct.inl.comp S.subtype
  have hi : Function.Injective i := SemidirectProduct.inl_injective.comp Subtype.val_injective
  have hXrho (s : S) : X (i s) = rho.character s := (hX s).trans (hRestriction s)
  have hRange := same_upper_actor_range psi S j hjsurj hconj rho X hXrho
  have hInner (s : S) : j (i s) = MulAut.conj s := by
    apply MulEquiv.ext
    intro t
    apply hi
    calc
      i (j (i s) t) = i s * i t * (i s)⁻¹ := hconj _ _
      _ = i (MulAut.conj s t) := by simp only [MulAut.conj_apply, map_mul, map_inv]
  have hXIrr : Representation.IsIrreducible
      (X.realization.representation.comp (originalS psi S).subtype) :=
    E6LiteralNormalRestrictionR44.upper_restriction_irreducible
      (Subgroup.zpowers psi).subtype S X rho hXrho
  have hp := generator_period_and_power psi f horder
  exact E6TwistedAntiMatchedR54.from_corrected_upper
    (normal psi) (originalS psi S) R.T R.hD R.noncomm R.n
    (SemidirectProduct.inr (generatorAut psi)) f R.hnD R.hn R.hphi hp.1 hp.2
    (by apply top_unique; intro q _; exact generator_spans psi q)
    R.commute R.square R.beta R.betaSquare R.nInverts R.phiInverts R.oddIndex R.betaOrder
    pi hpi hker chiN rho hInflate j hj hRange lift hlift i hInner (embedded_range psi S)
    X hXIrr hXrho hXfield hA (hSub _) hBB hBU

end Feit.E6TwistedAntiOriginalActorR54
