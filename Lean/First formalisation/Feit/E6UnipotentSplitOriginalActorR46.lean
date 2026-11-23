import Feit.E6UnipotentSplitLowerMatchedR46
import Feit.E6UnipotentSplitProductUpperR46
import Feit.E6LiteralNormalRestrictionR44
import Feit.VirtualCentralizerTheorem
import Feit.CarterCyclotomicConstituentWitnessR21

/-! The literal split E6 graph-field ambient and original covering actor.
The raw lower dictionary contains only the original subgroups, elements,
powers and source line. An arbitrary Malle extension and a K-valued graph
extension are precise established source inputs. The field HC constructor
supplies Z and its return; product normalization constructs the SAME X,
then its actual restriction supplies full actor invariance and the native
lower construction. No normalized upper, common return, lower character or
matched conclusion is a field of OriginalData. The HC caller eliminates Z.
The raw family allocation/census remains a separate application obligation. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6UnipotentSplitOriginalActorR46
open CyclicNormCarrier CharacterExtensions

universe u
variable {G Gamma : Type u} [Group G] [Finite G] [Group Gamma] [Finite Gamma]
  (phi : MulAut G) (action : Subgroup.zpowers phi × Gamma →* MulAut G)

abbrev OriginalA := G ⋊[action] (Subgroup.zpowers phi × Gamma)

instance : Finite (OriginalA phi action) :=
  Finite.of_equiv (G × (Subgroup.zpowers phi × Gamma)) SemidirectProduct.equivProd.symm

def originalD : Subgroup (OriginalA phi action) :=
  (SemidirectProduct.rightHom : OriginalA phi action →* Subgroup.zpowers phi × Gamma).ker

instance : (originalD phi action).Normal := MonoidHom.normal_ker _

def originalDEquiv : G ≃* originalD phi action where
  toFun g := ⟨SemidirectProduct.inl g, by simp [originalD]⟩
  invFun x := x.val.left
  left_inv g := rfl
  right_inv x := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · rfl
    · exact x.property.symm
  map_mul' x y := Subtype.ext (map_mul SemidirectProduct.inl x y)

def originalTheta (chi : Irr G) : Irr (originalD phi action) :=
  VirtualFiberProduct.pullbackIrr (originalDEquiv phi action).symm chi

theorem originalTheta_value (chi : Irr G) (d : originalD phi action) :
    originalTheta phi action chi d = chi d.val.left := by
  exact VirtualFiberProduct.pullbackIrr_apply _ _ _

theorem originalTheta_field (chi : Irr G) :
    (originalTheta phi action chi).field = chi.field :=
  VirtualCentralizer.pullbackIrr_field _ _

abbrev originalS (S : Subgroup G) : Subgroup (OriginalA phi action) :=
  E6LiteralNormalRestrictionR44.embedded action S

def fieldPoint : OriginalA phi action :=
  SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut phi,1)

def graphPoint (g : Gamma) : OriginalA phi action := SemidirectProduct.inr (1,g)

def quotientCoordinates : OriginalA phi action ⧸ originalD phi action ≃*
    Subgroup.zpowers phi × Gamma :=
  QuotientGroup.quotientKerEquivOfSurjective
    (SemidirectProduct.rightHom : OriginalA phi action →* Subgroup.zpowers phi × Gamma)
    SemidirectProduct.rightHom_surjective

abbrev graphAction : Gamma →* MulAut G := action.comp
  (MonoidHom.prod (1 : Gamma →* Subgroup.zpowers phi) (MonoidHom.id Gamma))

structure LowerSource (S : Subgroup G) (f : ℕ)
    (K : IntermediateField ℚ ℂ) (alpha : cyclotomicClosureˣ) where
  D0 : Subgroup (OriginalA phi action)
  [normalD0 : D0.Normal]
  L : Subgroup (OriginalA phi action)
  Delta : Subgroup (OriginalA phi action)
  commL : IsMulCommutative L
  commDelta : IsMulCommutative Delta
  hLS : L ≤ originalS phi action S
  hDD : Delta ≤ originalD phi action
  hSDDelta : originalS phi action S ⊔ Delta = originalD phi action
  g : Gamma
  graphGenerator : Subgroup.zpowers g = ⊤
  hD0 : originalD phi action ⊔ Subgroup.zpowers (graphPoint phi action g) = D0
  commute : ∀ l : L, ∀ d : Delta, Commute (l : OriginalA phi action) (d : OriginalA phi action)
  disjoint : L ⊓ Delta = ⊥
  noncomm : ¬ IsMulCommutative (originalS phi action S)
  h : OriginalA phi action
  c : L
  graphCentralizes : graphPoint phi action g ∈ Subgroup.centralizer (L : Set (OriginalA phi action))
  graphNormalizes : graphPoint phi action g ∈ Subgroup.normalizer (Delta : Set (OriginalA phi action))
  centralizes : h ∈ Subgroup.centralizer (L : Set (OriginalA phi action))
  normalizes : h ∈ Subgroup.normalizer (Delta : Set (OriginalA phi action))
  commutesGraph : Commute h (graphPoint phi action g)
  graphSquare : (graphPoint phi action g) ^ 2 = 1
  graphPeriod : period (originalD phi action) (graphPoint phi action g) = 2
  period : CyclicNormCarrier.period D0 h = f
  generator : Subgroup.zpowers (QuotientGroup.mk' D0 h) = ⊤
  power : h ^ f = (c : OriginalA phi action)
  coset : QuotientGroup.mk' (originalD phi action) h =
    QuotientGroup.mk' (originalD phi action) (fieldPoint phi action)
  lambda : L →* ℂˣ
  lambdaField : characterField (fun l => (lambda l : ℂ)) = K
  alphaPower : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ f = lambda c

attribute [instance] LowerSource.normalD0

structure OriginalData (chi : Irr G) (f : ℕ)
    (K : IntermediateField ℚ ℂ) (alpha : cyclotomicClosureˣ) where
  fieldAction : ∀ z : Subgroup.zpowers phi, action (z,1) = (z : MulAut G)
  N : Type u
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
  j : OriginalA phi action →* MulAut S
  injective : Function.Injective j
  onto : Function.Surjective j
  conjugation : ∀ a s, SemidirectProduct.inl ((j a s : S) : G) =
    a * SemidirectProduct.inl (s : G) * a⁻¹
  lift : OriginalA phi action →* MulAut N
  square : ∀ a n, pi (lift a n) = j a (pi n)
  lower : LowerSource phi action S f K alpha
  malleExtension : Nonempty (CharacterExtensions (originalD phi action) (originalTheta phi action chi))
  graphExtension : Irr (G ⋊[graphAction phi action] Gamma)
  graphField : graphExtension.field ≤ K
  graphTrace : ∀ g : G, graphExtension (SemidirectProduct.inl g) = chi g
  ambientModel : BrauerRealisationInput (OriginalA phi action)
  subgroupModels : ∀ H : Subgroup (OriginalA phi action), BrauerRealisationInput H
  actorModel : BrauerRealisationInput chiN.automorphismStabilizer
  actorSubgroupModels : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U

attribute [instance] OriginalData.groupN OriginalData.finiteN OriginalData.perfectN

variable {phi action}

/-- One actual field HC upper yields a matched realization for the SAME
original covering character. Z and its return disappear in the raw HC caller. -/
theorem OriginalData.finish {chi : Irr G} {f : ℕ}
    {K : IntermediateField ℚ ℂ} {alpha : cyclotomicClosureˣ}
    (O : OriginalData phi action chi f K alpha)
    (hK : K ≤ cyclotomicClosure) (hchiK : chi.field ≤ K)
    (hAmbient : BrauerRealisationInput (CyclicAutomorphismAmbient.Ambient phi))
    (Z : Irr (CyclicAutomorphismAmbient.Ambient phi))
    (hZ : ∀ g, Z (SemidirectProduct.inl g) = chi g)
    (hReturn : ∀ tau : (IntermediateField.restrict hK).fixingSubgroup,
      ∃ ell : CyclicAutomorphismAmbient.Ambient phi ⧸ CyclicAutomorphismAmbient.normal phi →* ℂˣ,
        Irr.galoisConjugate hAmbient tau.val Z =
          Z.twist (ell.comp (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi))) ∧
        (ell (CyclicAutomorphismAmbient.generator phi) : ℂ) =
          ((tau.val (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ)) :
    ∃ P : CyclotomicMatchedPairRealization O.N O.chiN O.chiN.automorphismStabilizer,
      P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  classical
  let X0 := O.malleExtension.some
  have hThetaK : (originalTheta phi action chi).field ≤ K :=
    (originalTheta_field phi action chi).le.trans hchiK
  obtain ⟨X,hReturns⟩ := E6UnipotentSplitProductUpperR46.from_constructed_field_upper
    phi action O.fieldAction (MulEquiv.refl (OriginalA phi action))
    chi (originalTheta phi action chi) (originalTheta_value phi action chi)
    K hK hThetaK alpha X0 O.graphExtension O.graphField O.graphTrace
    Z hZ hAmbient O.ambientModel (O.subgroupModels _) (O.subgroupModels _) hReturn
  have hX (g : G) : X.val (SemidirectProduct.inl g) = chi g := by
    exact (X.property (originalDEquiv phi action g)).trans
      (originalTheta_value phi action chi (originalDEquiv phi action g))
  letI : (originalS phi action O.S).Normal := by
    constructor
    intro x hx a
    obtain ⟨s,hs,rfl⟩ := hx
    rw [← O.conjugation a ⟨s,hs⟩]
    exact ⟨O.j a ⟨s,hs⟩,(O.j a ⟨s,hs⟩).property,rfl⟩
  letI := O.lower.commL
  letI := O.lower.commDelta
  let i : O.S →* OriginalA phi action := SemidirectProduct.inl.comp O.S.subtype
  have hi : Function.Injective i := SemidirectProduct.inl_injective.comp Subtype.val_injective
  have hSi : i.range = originalS phi action O.S := by
    ext a
    constructor
    · rintro ⟨s,rfl⟩
      exact Subgroup.mem_map.mpr ⟨s,s.property,rfl⟩
    · intro ha
      obtain ⟨s,hs,rfl⟩ := Subgroup.mem_map.mp ha
      exact ⟨⟨s,hs⟩,rfl⟩
  have hSD : originalS phi action O.S ≤ originalD phi action := by
    rintro x ⟨s,hs,rfl⟩
    simp [originalD]
  have hXrho (s : O.S) : X.val (i s) = O.rho.character s :=
    (hX s).trans (O.restriction s)
  have hfixed : O.rho.automorphismStabilizer = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨g,rfl⟩ := O.onto a
    intro s
    calc
      O.rho.character (O.j g s) = X.val (i (O.j g s)) := (hXrho _).symm
      _ = X.val (g * i s * g⁻¹) := congrArg X.val (O.conjugation g s)
      _ = X.val (i s) := X.val.apply_conj (i s) g
      _ = O.rho.character s := hXrho s
  have hRange : O.j.range = O.rho.automorphismStabilizer :=
    (MonoidHom.range_eq_top.mpr O.onto).trans hfixed.symm
  have hInner (s : O.S) : O.j (i s) = MulAut.conj s := by
    apply MulEquiv.ext
    intro t
    apply hi
    calc
      i (O.j (i s) t) = i s * i t * (i s)⁻¹ := O.conjugation _ _
      _ = i (MulAut.conj s t) := by simp only [MulAut.conj_apply,map_mul,map_inv]
  have hXIrr : Representation.IsIrreducible
      (X.val.realization.representation.comp (originalS phi action O.S).subtype) :=
    E6LiteralNormalRestrictionR44.upper_restriction_irreducible action O.S X.val O.rho hXrho
  have hUpper : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure K sigma →
      ∃ ell : OriginalA phi action ⧸ originalD phi action →* ℂˣ,
        Irr.galoisConjugate O.ambientModel sigma X.val =
          X.val.twist (ell.comp (QuotientGroup.mk' (originalD phi action))) ∧
        ell (QuotientGroup.mk' (originalD phi action) (fieldPoint phi action)) =
          CyclotomicKummerCocycle.complexRatio alpha sigma ∧
        ell (QuotientGroup.mk' (originalD phi action) (graphPoint phi action O.lower.g)) = 1 := by
    intro sigma hfix
    let tau : (IntermediateField.restrict hK).fixingSubgroup :=
      ⟨sigma,(IntermediateField.mem_fixingSubgroup_iff _ sigma).mpr
        ((fixesFieldInCyclotomicClosure_iff hK sigma).mp hfix)⟩
    obtain ⟨ell,hx,he,hg⟩ := hReturns tau
    exact ⟨ell,hx,he,hg O.lower.g⟩
  exact E6UnipotentSplitLowerMatchedR46.from_same_upper
    (originalS phi action O.S) (originalD phi action) O.lower.D0 O.lower.L O.lower.Delta
    hSD O.lower.hLS O.lower.hDD O.lower.hSDDelta
    (graphPoint phi action O.lower.g) (fieldPoint phi action) O.lower.h f O.lower.hD0
    O.lower.commute O.lower.disjoint O.lower.noncomm O.lower.graphCentralizes
    O.lower.graphNormalizes O.lower.centralizes O.lower.normalizes O.lower.commutesGraph
    O.lower.graphSquare O.lower.graphPeriod O.lower.period O.lower.generator
    O.lower.c O.lower.power (quotientCoordinates phi action) O.lower.g (by rfl)
    O.lower.graphGenerator O.lower.coset O.lower.lambda K O.lower.lambdaField alpha O.lower.alphaPower
    O.pi O.surjective O.kernel O.chiN O.rho O.inflate O.j O.injective hRange
    O.lift O.square i hInner hSi X.val hXIrr hXrho O.ambientModel O.subgroupModels
    O.actorModel O.actorSubgroupModels hUpper

end Feit.E6UnipotentSplitOriginalActorR46
