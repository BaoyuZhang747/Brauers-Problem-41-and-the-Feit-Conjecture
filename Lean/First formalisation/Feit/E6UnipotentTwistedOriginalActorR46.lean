import Feit.E6UnipotentTwistedLowerMatchedR46
import Feit.E6TwistedOriginalAmbientR46
import Feit.CarterCyclotomicConstituentWitnessR21

/-! Raw geometric inputs for the SAME original twisted E6 Lang carrier and
the original covering actor. The source supplies the original subgroup,
normalizer, power and cyclic-line data. Its lower line, lower field and
matched realization are constructed by the native lower join. This file
still takes a constructed upper as an intermediate; the HC source caller
eliminates it. The record contains no matched or return conclusion. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6UnipotentTwistedOriginalActorR46
open CyclicNormCarrier CyclicAutomorphismAmbient
open E6TwistedOriginalAmbientR46

structure LowerSource {A : Type} [Group A] [Finite A]
    (S D : Subgroup A) [D.Normal] (phi : A) (f : ℕ)
    (K : IntermediateField ℚ ℂ) (alpha : cyclotomicClosureˣ) where
  L : Subgroup A
  Delta : Subgroup A
  commL : IsMulCommutative L
  commDelta : IsMulCommutative Delta
  hLS : L ≤ S
  hDD : Delta ≤ D
  hSDDelta : S ⊔ Delta = D
  commute : ∀ l : L, ∀ d : Delta, Commute (l : A) (d : A)
  disjoint : L ⊓ Delta = ⊥
  noncomm : ¬ IsMulCommutative S
  h : A
  gamma : A
  c : L
  centralizes : h ∈ Subgroup.centralizer (L : Set A)
  normalizes : h ∈ Subgroup.normalizer (Delta : Set A)
  gammaSquare : gamma ^ 2 = 1
  cGamma : Commute (c : A) gamma
  period : CyclicNormCarrier.period D h = 2 * f
  power : h ^ f = (c : A) * gamma
  coset : QuotientGroup.mk' D h = QuotientGroup.mk' D phi
  lambda : L →* ℂˣ
  lambdaField : characterField (fun l => (lambda l : ℂ)) = K
  alphaPower : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ (2 * f) =
    (lambda c) ^ 2

variable {G N : Type} [Group G] [Finite G] [Group N] [Finite N] [Group.IsPerfect N]
  (phi : MulAut G) (S : Subgroup G) (f : ℕ)
  (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
  (alpha : cyclotomicClosureˣ)

/-- The literal original cyclic ambient, not an independently isomorphic
copy, receives the same HC upper and its one quotient line. -/
theorem from_constructed_upper
    (R : LowerSource (originalS phi S) (normal phi)
      (SemidirectProduct.inr (generatorAut phi)) f K alpha)
    (chi : Irr G) (rho : OrdinaryIrreducibleCharacter S)
    (hRestriction : ∀ s : S, chi (s : G) = rho.character s)
    (pi : N →* S) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (chiN : OrdinaryIrreducibleCharacter N)
    (hInflate : ∀ n, chiN.character n = rho.character (pi n))
    (j : Ambient phi →* MulAut S) (hj : Function.Injective j)
    (hjsurj : Function.Surjective j)
    (hconj : ∀ a s, SemidirectProduct.inl ((j a s : S) : G) =
      a * SemidirectProduct.inl (s : G) * a⁻¹)
    (lift : Ambient phi →* MulAut N)
    (hlift : ∀ a n, pi (lift a n) = j a (pi n))
    (hA : BrauerRealisationInput (Ambient phi))
    (hSub : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiN.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U)
    (X : Irr (Ambient phi)) (hX : ∀ g, X (SemidirectProduct.inl g) = chi g)
    (hReturn : ∀ tau : (IntermediateField.restrict hK).fixingSubgroup,
      ∃ ell : Ambient phi ⧸ normal phi →* ℂˣ,
        Irr.galoisConjugate hA tau.val X = X.twist (ell.comp (QuotientGroup.mk' (normal phi))) ∧
        (ell (CyclicAutomorphismAmbient.generator phi) : ℂ) =
          ((tau.val (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ)) :
    ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
      P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  letI : (originalS phi S).Normal := originalS_normal phi S j hconj
  letI := R.commL
  letI := R.commDelta
  let i : S →* Ambient phi := SemidirectProduct.inl.comp S.subtype
  have hi : Function.Injective i := SemidirectProduct.inl_injective.comp Subtype.val_injective
  have hSi : i.range = originalS phi S := by
    ext a
    constructor
    · rintro ⟨s,rfl⟩
      exact Subgroup.mem_map.mpr ⟨s,s.property,rfl⟩
    · intro ha
      obtain ⟨s,hs,rfl⟩ := Subgroup.mem_map.mp ha
      exact ⟨⟨s,hs⟩,rfl⟩
  have hXrho (s : S) : X (i s) = rho.character s := (hX s).trans (hRestriction s)
  have hfixed : rho.automorphismStabilizer = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨g,rfl⟩ := hjsurj a
    intro s
    calc
      rho.character (j g s) = X (i (j g s)) := (hXrho _).symm
      _ = X (g * i s * g⁻¹) := congrArg X (hconj g s)
      _ = X (i s) := X.apply_conj (i s) g
      _ = rho.character s := hXrho s
  have hRange : j.range = rho.automorphismStabilizer :=
    (MonoidHom.range_eq_top.mpr hjsurj).trans hfixed.symm
  have hInner (s : S) : j (i s) = MulAut.conj s := by
    apply MulEquiv.ext
    intro t
    apply hi
    calc
      i (j (i s) t) = i s * i t * (i s)⁻¹ := hconj _ _
      _ = i (MulAut.conj s t) := by simp only [MulAut.conj_apply, map_mul, map_inv]
  have hXIrr : Representation.IsIrreducible
      (X.realization.representation.comp (originalS phi S).subtype) :=
    E6LiteralNormalRestrictionR44.upper_restriction_irreducible
      (Subgroup.zpowers phi).subtype S X rho hXrho
  have hUpper : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure K sigma →
      ∃ ell : Ambient phi ⧸ normal phi →* ℂˣ,
        Irr.galoisConjugate hA sigma X = X.twist (ell.comp (QuotientGroup.mk' (normal phi))) ∧
        ell (QuotientGroup.mk' (normal phi) (SemidirectProduct.inr (generatorAut phi))) =
          CyclotomicKummerCocycle.complexRatio alpha sigma := by
    intro sigma hfix
    let tau : (IntermediateField.restrict hK).fixingSubgroup :=
      ⟨sigma, (IntermediateField.mem_fixingSubgroup_iff _ sigma).mpr
        ((fixesFieldInCyclotomicClosure_iff hK sigma).mp hfix)⟩
    obtain ⟨ell,hx,he⟩ := hReturn tau
    refine ⟨ell,hx,?_⟩
    apply Units.ext
    change (ell (CyclicAutomorphismAmbient.generator phi) : ℂ) =
      ((CyclotomicKummerCocycle.ratio alpha sigma : cyclotomicClosure) : ℂ)
    rw [CyclotomicKummerCocycle.ratio_val]
    exact he
  obtain ⟨Y,hYL,hYh,P,hPf,hPd⟩ :=
    E6UnipotentTwistedLowerMatchedR46.from_same_upper
      (originalS phi S) (normal phi) R.L R.Delta (originalS_le_normal phi S)
      R.hLS R.hDD R.hSDDelta R.commute R.disjoint R.noncomm
      (SemidirectProduct.inr (generatorAut phi)) R.h R.gamma f R.c
      R.centralizes R.normalizes R.gammaSquare R.cGamma R.period R.power R.coset
      (by apply top_unique; intro q _; exact generator_spans phi q)
      R.lambda K R.lambdaField alpha R.alphaPower
      pi hpi hker chiN rho hInflate j hj hRange lift hlift i hInner hSi
      X hXIrr hXrho hA hSub hBB hBU hUpper
  exact ⟨P,hPf,hPd⟩

end Feit.E6UnipotentTwistedOriginalActorR46
