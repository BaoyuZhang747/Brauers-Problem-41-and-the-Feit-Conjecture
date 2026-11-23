import Feit.E6TwistedAntiUnequalActorR54

/-! Original unequal-label ANTI application on the literal phi-squared ambient.
The SAME primitive range produces the upper character, the invariant torus
character produces the lower line, and the actual character label transport
produces the full stabilizer image. No extension, field, return, stabilizer
or matched-pair outcome is supplied. The source/geometry population remains
internal and is not replaced by the finite label census. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.E6TwistedAntiUnequalApplicationR54
open Representation StandardMatrixProductCornerR2 MatrixProductRangeIrreducibilityR2
open CyclicAutomorphismAmbient E6TwistedOriginalAmbientR46 CyclicNormCarrier
variable {G : Type} [Group G] [Finite G]
  (phi : MulAut G) (htwo : 2 ∣ orderOf phi) (S : Subgroup G)

variable (K : IntermediateField ℚ ℂ) {V Idx J : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype Idx] [DecidableEq Idx] (dims : Idx → Type*)
  [∀ i, Fintype (dims i)] [∀ i, DecidableEq (dims i)]
  (rho : Representation K G V)
  (alpha : MatrixProduct (K := K) dims ≃ₐ[K] IntertwiningMap rho rho)
  (M : CoxeterMatrix J) (q : J → K)
  (H : CoxeterHeckePresentationR2.Algebra K M q →ₐ[K] MatrixProduct (K := K) dims)
  (hH : Function.Surjective H)
  (f : MatrixProduct (K := K) dims →ₐ[K] MatrixProduct (K := K) dims)
  (hind : ∀ t, LinearIndependent K
    ![H (CoxeterHeckePresentationR2.generator K M q t), (1 : MatrixProduct (K := K) dims)])
  (hq : ∀ t, q t ≠ 0) (hq1 : ∀ t, q t ≠ 1)
  (hline : ∀ t, ∃ c : K, f (H (CoxeterHeckePresentationR2.generator K M q t)) =
    c • H (CoxeterHeckePresentationR2.generator K M q t))
  (C : (Module.End K V)ˣ)
  (hconj : ∀ a : MatrixProduct (K := K) dims, (alpha (f a)).toLinearMap =
    C.val * (alpha a).toLinearMap * C.inv)
  (hcov : ∀ g, C.val * rho g * C.inv = rho ((phi ^ 2) g))
  (hperiod : C ^ orderOf (phi ^ 2) = 1) (i : Idx) (j : dims i)

local notation "Full" => E6InvolutionHeckeFixedRangesR43.commutes rho alpha M q H hH
  f hind hq hq1 hline C hconj
local notation "U" => B3ConnectedRationalRangesR50.upperCharacter K dims rho alpha i j
  (phi ^ 2) C Full hcov hperiod

variable {N : Type} [Group N] [Finite N] [Group.IsPerfect N]

include htwo hH hind hq hq1 hline hconj hcov hperiod in
theorem from_original_unequal_range
    (R : E6TwistedAntiFixedApplicationR54.FixedLowerSource (phi ^ 2) S) (hK : K = cyclotomicField (orderOf R.beta))
    (chi : OrdinaryIrreducibleCharacter G)
    (hchi : ∀ g, (IntegralReduction.baseChange (k := ℂ)
      (imageIdempotent dims rho alpha i j).range.toRepresentation).character g = chi.character g)
    (chiS : OrdinaryIrreducibleCharacter S)
    (hRestriction : ∀ s : S, chi.character (s : G) = chiS.character s)
    (pi : N →* S) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (chiN : OrdinaryIrreducibleCharacter N)
    (hInflate : ∀ x, chiN.character x = chiS.character (pi x))
    (fullActor : Ambient phi →* MulAut S) (hfullActor : Function.Injective fullActor)
    (hfullSurj : Function.Surjective fullActor)
    (hfullConj : ∀ a s, SemidirectProduct.inl ((fullActor a s : S) : G) =
      a * SemidirectProduct.inl (s : G) * a⁻¹)
    (characters : (Fin 2 × Fin 2) → S → ℂ)
    (hnormal : ∀ (g : G) (p : Fin 2 × Fin 2) (s : S),
      characters p (fullActor (SemidirectProduct.inl g) s) = characters p s)
    (hswap : ∀ (a b : Fin 2) (s : S),
      characters (b,a) (fullActor (CyclicAutomorphismRepresentationR14.generatorElement phi) s) =
        characters (a,b) s)
    (hinjective : Function.Injective characters) (a b : Fin 2) (hne : a ≠ b)
    (hlabel : characters (a,b) = chiS.character)
    (lift : Ambient (phi ^ 2) →* MulAut N)
    (hlift : ∀ x n, pi (lift x n) =
      fullActor (CyclicSquareAmbientR19.inclusion phi x) (pi n))
    (hA : BrauerRealisationInput (Ambient (phi ^ 2)))
    (hSub : ∀ T : Subgroup (Ambient (phi ^ 2)), BrauerRealisationInput T)
    (hBB : BrauerRealisationInput chiN.automorphismStabilizer)
    (hBU : ∀ T : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput T) :
    ∃ Y : carrier R.T (SemidirectProduct.inr (generatorAut (phi ^ 2))) →* ℂˣ,
      (∀ t : R.T, Y (Subgroup.inclusion
        (le_carrier R.T (SemidirectProduct.inr (generatorAut (phi ^ 2)))) t) = R.beta t) ∧
      Y (CyclicNormCarrier.generator R.T (SemidirectProduct.inr (generatorAut (phi ^ 2)))) = 1 ∧
      ∃ pair : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
        pair.pair.alpha.field = cyclotomicField (orderOf R.beta) ∧ pair.pair.alpha.degree = 1 := by
  let actor := E6TwistedAntiUnequalActorR54.squareActor phi S fullActor
  have hactor : Function.Injective actor :=
    E6TwistedAntiUnequalActorR54.squareActor_injective phi S fullActor hfullActor
  have hActorConj : ∀ x s, SemidirectProduct.inl ((actor x s : S) : G) =
      x * SemidirectProduct.inl (s : G) * x⁻¹ :=
    E6TwistedAntiUnequalActorR54.squareActor_conjugation phi S fullActor hfullConj
  letI := R.commT
  letI : (originalS (phi ^ 2) S).Normal := originalS_normal (phi ^ 2) S actor hActorConj
  let X := Irr.ofOrdinary (U)
  let emb : S →* Ambient (phi ^ 2) := SemidirectProduct.inl.comp S.subtype
  have hemb : Function.Injective emb := SemidirectProduct.inl_injective.comp Subtype.val_injective
  have hXrho (s : S) : X (emb s) = chiS.character s :=
    (B3ConnectedRationalRangesR50.upperCharacter_inl K dims rho alpha i j (phi ^ 2) C
      Full hcov hperiod s).trans ((hchi s).trans (hRestriction s))
  have hRange := E6TwistedAntiUnequalActorR54.squareActor_range phi htwo S fullActor
    characters hnormal hswap hfullSurj hinjective a b hne chiS hlabel
  have hInner (s : S) : actor (emb s) = MulAut.conj s := by
    apply MulEquiv.ext
    intro t
    apply hemb
    calc
      emb (actor (emb s) t) = emb s * emb t * (emb s)⁻¹ := hActorConj _ _
      _ = emb (MulAut.conj s t) := by simp only [MulAut.conj_apply, map_mul, map_inv]
  have hXIrr : Representation.IsIrreducible
      (X.realization.representation.comp (originalS (phi ^ 2) S).subtype) :=
    E6LiteralNormalRestrictionR44.upper_restriction_irreducible
      (Subgroup.zpowers (phi ^ 2)).subtype S X chiS hXrho
  have hField : X.field ≤ cyclotomicField (orderOf R.beta) := by
    change (U).field ≤ _
    rw [← hK]
    exact B3ConnectedRationalRangesR50.upperCharacter_field_le K dims rho alpha i j
      (phi ^ 2) C Full hcov hperiod
  obtain ⟨hinter, Y, hT, hg⟩ := E6TwistedAntiFixedApplicationR54.exists_fixed_line (phi ^ 2) S R
  have hSD := originalS_le_normal (phi ^ 2) S
  have hfields := E6TwistedAntiTorusFieldR54.same_lower_fields (normal (phi ^ 2))
    (originalS (phi ^ 2) S) R.T (SemidirectProduct.inr (generatorAut (phi ^ 2))) hSD
    R.normalizes hinter R.beta R.oddIndex R.betaOrder Y hT hg
  have hSup : originalS (phi ^ 2) S ⊔ carrier R.T
      (SemidirectProduct.inr (generatorAut (phi ^ 2))) = ⊤ := by
    simpa only [one_mul] using E6TwistedAntiCorrectedLineR54.corrected_supplement
      (originalS (phi ^ 2) S) (normal (phi ^ 2)) R.T (1 : Ambient (phi ^ 2))
      (SemidirectProduct.inr (generatorAut (phi ^ 2))) (normal (phi ^ 2)).one_mem R.hD
      (by apply top_unique; intro x _; exact generator_spans (phi ^ 2) x)
  have hProper := E6TwistedAntiMatchedR54.carrier_proper (normal (phi ^ 2))
    (originalS (phi ^ 2) S) R.T (SemidirectProduct.inr (generatorAut (phi ^ 2))) hSD hinter R.noncomm
  obtain ⟨pair, hf, hd⟩ := E6TwistedAntiMatchedR54.from_same_upper_and_line
    (originalS (phi ^ 2) S) (carrier R.T (SemidirectProduct.inr (generatorAut (phi ^ 2))))
    pi hpi hker chiN chiS hInflate actor hactor hRange lift hlift emb hInner
    (E6TwistedAntiOriginalActorR54.embedded_range (phi ^ 2) S) X hXIrr hXrho
    Y hSup hProper (cyclotomicField (orderOf R.beta)) hField hfields.1.le hfields.2
    hA (hSub _) hBB hBU
  exact ⟨Y, hT, hg, pair, hf, hd⟩

end Feit.E6TwistedAntiUnequalApplicationR54
