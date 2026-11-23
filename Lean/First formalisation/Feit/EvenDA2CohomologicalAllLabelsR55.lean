import Feit.EvenDOriginalA2AllLabelsLeviR48
import Feit.EvenDRightTorusProjectorR44

/-! Construct the A2 full-actor projected virtuals from the same compact-support
geometry and literal finite action. The right-torus character and stabilizer
map are constructed; the actor group is never averaged away. The published
ordinary DL comparison, series census and original index-three raw geometry
stay explicit. No arbitrary geometric virtual or its integrality is an input.
Actual original geometry, label population and cover identification remain
INTERNAL application obligations; this is split-D graph triality, not 3D4. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.EvenDA2CohomologicalAllLabelsR55
open ClassicalCompactSupportInterfaceR8 F4EqualTorusStabilizerR35
open EvenDRightTorusProjectorR44 IsotypicStabilizerTraceR2
open EvenDOriginalBranchEmbeddingR46 EvenDTrialityA2InvarianceR44

section Restriction
variable {V T E : Type} [Group V] [CommGroup T] [Group E]
  [Finite V] [Finite T] [Finite E]
  (a : E →* MulAut V) (b : E →* MulAut T) (eta : Irr T)
  (heta : ∀ e t, eta (b e t) = eta t)
  {k : Type} [Field k] {p : ℕ}
  (C : PublishedCompactSupport k p) (X : Geometry k) (ell : CoefficientPrime p)
  (action : Carrier a b →* CategoryTheory.Aut X.obj)
local instance : Fintype T := Fintype.ofFinite _
local instance : Fintype (torus a b) := Fintype.ofFinite _

private theorem raw_restriction (hdegree : eta.degree = 1) (R : VirtualCharacter V)
    (hDL : ∀ n : V, (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t *
      eulerTrace C X ell action (SemidirectProduct.inl (n,t)) =
        VirtualCharacter.character R n) (n : V) :
    (Nat.card (torus a b) : ℂ)⁻¹ * ∑ t : torus a b,
      torusCharacter a b (rightParameter eta) t⁻¹ *
        VirtualCharacter.character (F4EqualCohomologyR35.omega C X ell action)
          (inclusion (torus a b) (torusCharacter a b (rightParameter eta))
            (stabilizerMap a b (rightParameter eta)
              (rightParameter_invariant b eta heta) (SemidirectProduct.inl n)) * t) =
      VirtualCharacter.character R n := by
  have h := cohomological_restriction a b eta heta C X ell action hdegree R hDL n
  simpa only [cohomological, EvenDRightTorusProjectorR44.projected,
    F4EqualVirtualProjectorR35.character_formula, Irr.apply_one,
    torusCharacter_degree, rightParameter_degree, hdegree, Nat.cast_one, one_div] using h
end Restriction

variable {S B TU TL : Type} [Group S] [Group B] [CommGroup TU] [CommGroup TL]
  [Finite S] [Finite B] [Finite TU] [Finite TL]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S) = a z m)
  (cU : B →* MulAut TU) (cL : B →* MulAut TL)
  (etaU : Irr TU) (etaL : Irr TL)
  (hetaU : ∀ z t, etaU (cU z t) = etaU t)
  (hetaL : ∀ z t, etaL (cL z t) = etaL t)
  {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
  (hp : p.Prime) (C : PublishedCompactSupport k p) (hInt : IntegerTraceInput C)
  (XU XL : Geometry k) (ell : CoefficientPrime p)
  (actionU : Carrier a cU →* CategoryTheory.Aut XU.obj)
  (actionL : Carrier b cL →* CategoryTheory.Aut XL.obj)

local instance : Fintype TU := Fintype.ofFinite _
local instance : Fintype TL := Fintype.ofFinite _
local instance : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
local instance : Finite (M ⋊[b] B) :=
  Finite.of_equiv (M × B) SemidirectProduct.equivProd.symm

include hab hetaU hetaL hp hInt in
/-- Same actual cohomology supplies both terms; the retained ordinary-series
argument derives all three matched pairs, including the middle 4-minus-3 term. -/
theorem original_all_three_labels
    (hdegreeU : etaU.degree = 1) (hdegreeL : etaL.degree = 1)
    (RU : VirtualCharacter S) (RL : VirtualCharacter M)
    (hDLU : ∀ n : S, (Nat.card TU : ℂ)⁻¹ * ∑ t : TU, etaU t *
      eulerTrace C XU ell actionU (SemidirectProduct.inl (n,t)) =
        VirtualCharacter.character RU n)
    (hDLL : ∀ m : M, (Nat.card TL : ℂ)⁻¹ * ∑ t : TL, etaL t *
      eulerTrace C XL ell actionL (SemidirectProduct.inl (m,t)) =
        VirtualCharacter.character RL m)
    (chi : Label → Irr S) (beta : Label → Irr M)
    (epsilon q delta : ℤ) (hepsilon : epsilon * epsilon = 1)
    (hq : 2 ≤ q) (hdelta : delta = 1 ∨ delta = -1)
    (hdegreeBeta : ∀ l, ((beta l).degree : ℤ) = degree q delta l)
    (scale : ℚ) (hscale : scale ≠ 0)
    (hdegreeChi : ∀ l, ((chi l).degree : ℚ) = scale * (degree q delta l : ℚ))
    (hseriesChi : ∀ z l, Irr.domainConjugate (a z) (chi l) ∈ Set.range chi)
    (hseriesBeta : ∀ z l, Irr.domainConjugate (b z) (beta l) ∈ Set.range beta)
    (hsupport : RL.support ⊆ {beta .trivial, beta .middle, beta .steinberg})
    (htrivial : RL (beta .trivial) = 1) (hsteinberg : RL (beta .steinberg) = delta)
    (hdegreeRL : VirtualCharacter.degree RL = delta * (q+delta) * (q^2+delta*q+1))
    (htrans : ∀ l, RU (chi l) = epsilon * RL (beta l))
    (hfieldU : ∀ l, etaU.field ≤ (beta l).field)
    (hfieldL : ∀ l, etaL.field ≤ (beta l).field)
    (Actor : Subgroup ((S ⋊[a] B) ⧸ EvenDOriginalAmbientFibreR44.normal a))
    (hindex : Actor.index = 3)
    (G2 : EvenDOriginalPreimageSourceR48.Source
      (EvenDOriginalAmbientFibreR44.normal a) (EvenDOriginalAmbientFibreR44.lower a M b hab)
      Actor (EvenDOriginalVirtualMatchedR44.upper a (chi .middle))
      (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab (beta .middle)))
    (hproper : M ≠ ⊤) (hcentre : Subgroup.center S = ⊥)
    (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z = 1)
    (hfields : ∀ l, (chi l).field ≤ (beta l).field)
    (hfull : ∀ l, ∀ f : fullAmbient (chi l), ∃ n : S, ∃ z : B,
      f.val = MulAut.conj n * a z)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∀ l, ∃ P : CyclotomicMatchedPairRealization S (chi l).realization (fullAmbient (chi l)),
      ∃ f : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
        (∀ m, P.normalEquiv ⟨(f m).val, (f m).property.1⟩ = (m : S)) ∧
        (∀ m, P.pair.alpha.character (f m) = (beta l).realization.character m) ∧
        P.pair.alpha.field = (beta l).field := by
  exact EvenDOriginalA2AllLabelsLeviR48.original_all_three_labels_full_stabilizer_Levi
    a M b hab (torus a cU) (torus b cL)
    (torusCharacter a cU (rightParameter etaU)) (torusCharacter b cL (rightParameter etaL))
    (stabilizerMap a cU (rightParameter etaU) (rightParameter_invariant cU etaU hetaU))
    (stabilizerMap b cL (rightParameter etaL) (rightParameter_invariant cL etaL hetaL))
    (F4EqualCohomologyR35.omega C XU ell actionU) (F4EqualCohomologyR35.omega C XL ell actionL)
    (by simpa only [torusCharacter_degree, rightParameter_degree] using hdegreeU)
    (by simpa only [torusCharacter_degree, rightParameter_degree] using hdegreeL)
    RU RL (raw_restriction a cU etaU hetaU C XU ell actionU hdegreeU RU hDLU)
    (raw_restriction b cL etaL hetaL C XL ell actionL hdegreeL RL hDLL)
    chi beta epsilon q delta hepsilon hq hdelta hdegreeBeta scale hscale hdegreeChi
    hseriesChi hseriesBeta hsupport htrivial hsteinberg hdegreeRL htrans
    (F4EqualCohomologyR35.omega_integer C XU ell actionU hp hInt)
    (F4EqualCohomologyR35.omega_integer C XL ell actionL hp hInt)
    (by simpa only [torusCharacter_field, rightParameter_field] using hfieldU)
    (by simpa only [torusCharacter_field, rightParameter_field] using hfieldL)
    Actor hindex G2 hproper hcentre houter hfields hfull hBrauer

end Feit.EvenDA2CohomologicalAllLabelsR55
