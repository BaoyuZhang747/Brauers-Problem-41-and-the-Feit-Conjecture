import Feit.E6UnipotentTwistedOriginalActorR46

/-! Original simply connected cover, its adjoint restriction and the same
Lang carrier. This record is a raw-source dictionary, with no extension,
lower-character, return or matched-pair conclusion as a field. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6UnipotentTwistedOriginalDataR46
open CyclicAutomorphismAmbient E6TwistedOriginalAmbientR46
open E6UnipotentTwistedOriginalActorR46

structure OriginalData {G : Type} [Group G] [Finite G]
    (phi : MulAut G) (chi : Irr G) (f : ℕ)
    (K : IntermediateField ℚ ℂ) (alpha : cyclotomicClosureˣ) where
  N : Type
  [groupN : Group N]
  [finiteN : Finite N]
  [perfectN : Group.IsPerfect N]
  S : Subgroup G
  rho : OrdinaryIrreducibleCharacter S
  restriction : ∀ s : S, chi (s : G) = rho.character s
  pi : N →* S
  surjective : Function.Surjective pi
  kernel : pi.ker = Subgroup.center N
  chiN : OrdinaryIrreducibleCharacter N
  inflate : ∀ n, chiN.character n = rho.character (pi n)
  j : Ambient phi →* MulAut S
  injective : Function.Injective j
  onto : Function.Surjective j
  conjugation : ∀ a s, SemidirectProduct.inl ((j a s : S) : G) =
    a * SemidirectProduct.inl (s : G) * a⁻¹
  lift : Ambient phi →* MulAut N
  square : ∀ a n, pi (lift a n) = j a (pi n)
  lower : LowerSource (originalS phi S) (normal phi)
    (SemidirectProduct.inr (generatorAut phi)) f K alpha
  subgroupModels : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H
  actorModel : BrauerRealisationInput chiN.automorphismStabilizer
  actorSubgroupModels : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U

attribute [instance] OriginalData.groupN OriginalData.finiteN OriginalData.perfectN

variable {G : Type} [Group G] [Finite G] {phi : MulAut G} {chi : Irr G} {f : ℕ}
  {K : IntermediateField ℚ ℂ} {alpha : cyclotomicClosureˣ}

/-- This forwarding theorem adds no mathematical assumption or credit. -/
theorem OriginalData.finish (O : OriginalData phi chi f K alpha)
    (hK : K ≤ cyclotomicClosure) (hA : BrauerRealisationInput (Ambient phi))
    (X : Irr (Ambient phi)) (hX : ∀ g, X (SemidirectProduct.inl g) = chi g)
    (hReturn : ∀ tau : (IntermediateField.restrict hK).fixingSubgroup,
      ∃ ell : Ambient phi ⧸ normal phi →* ℂˣ,
        Irr.galoisConjugate hA tau.val X = X.twist (ell.comp (QuotientGroup.mk' (normal phi))) ∧
        (ell (CyclicAutomorphismAmbient.generator phi) : ℂ) =
          ((tau.val (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ)) :
    ∃ P : CyclotomicMatchedPairRealization O.N O.chiN O.chiN.automorphismStabilizer,
      P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 :=
  from_constructed_upper phi O.S f K hK alpha O.lower chi O.rho O.restriction
    O.pi O.surjective O.kernel O.chiN O.inflate O.j O.injective O.onto O.conjugation
    O.lift O.square hA O.subgroupModels O.actorModel O.actorSubgroupModels X hX hReturn

end Feit.E6UnipotentTwistedOriginalDataR46
