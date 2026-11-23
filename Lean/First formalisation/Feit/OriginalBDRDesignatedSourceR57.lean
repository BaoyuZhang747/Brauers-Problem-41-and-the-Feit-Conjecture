import Feit.OriginalBDRActualTorusDataR57
import Feit.EvenDNormalSeriesProjectionR57
import Mathlib.Topology.KrullDimension

/-! WORK, DEFINITION ONLY: the fixed original two-parabolic BDR domain.
No source inhabitant, original dictionary population or registration is asserted.
The two ambient groups and Levis are identified by scheme isomorphisms and
literal point maps. The dual parabolics are matched by their ACTUAL root
subgroups under the same fixed root/coroot duality. Positive Frobenius remains
a separate full-lattice equation; schematic image data remain in each Model.

The single source clause is at ONE designated P, C and complete dictionary,
outside its proposition. It is not universal over arbitrary replacement
cohomology/source records. Its finite normal trace is the prescribed action
on the actual published Y, and its sign is fixed by topological Krull dimension.
The right projection uses inverse beta values. Only the characteristic-zero
finite geometric action is compared; arithmetic Frobenius/Tate eigenvalues
and outer actors are not discarded by an alleged cohomology isomorphism. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Feit.OriginalBDRDesignatedSourceR57
open GeneralReductiveDLSourceR57 OriginalBDRActualTorusDataR57
open GroupSchemeFixedPointActionR8 AlgebraicSchemeActionR8
open AlgebraicHomogeneousQuotientStatementR8 ClassicalCompactSupportInterfaceR8

local instance overFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Over (Spec (CommRingCat.of K))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- The same ambient/F/Levi, with finite coordinates fixed by their scheme maps. -/
structure CommonParabolics (D₀ D₁ : Model F K) where
  upper : D₁.G ≅ D₀.G
  lower : D₁.M ≅ D₀.M
  upperFrobenius : D₁.sigma ≫ upper.hom = upper.hom ≫ D₀.sigma
  lowerFrobenius : D₁.sigmaM ≫ lower.hom = lower.hom ≫ D₀.sigmaM
  inclusion : D₁.iM ≫ D₁.iP ≫ upper.hom = lower.hom ≫ D₀.iM ≫ D₀.iP
  upperFixed : fixedPoints K D₁.sigma ≃* fixedPoints K D₀.sigma
  lowerFixed : fixedPoints K D₁.sigmaM ≃* fixedPoints K D₀.sigmaM
  upperFixed_val : ∀ x, (upperFixed x).val = x.val ≫ upper.hom.hom.hom
  lowerFixed_val : ∀ x, (lowerFixed x).val = x.val ≫ lower.hom.hom.hom

/-- Actual containment of the entire root subgroup as a group-scheme map. -/
def RootIn {G H : Grp (Over (Spec (CommRingCat.of K)))}
    (u : RootGroup G) (i : H ⟶ G) : Prop :=
  ∃ j : u.U ⟶ H, j ≫ i = u.i

/-- The literal maximality condition from the retained all-torus index. -/
def MaximalTorus {G T : Grp (Over (Spec (CommRingCat.of K)))}
    (i : T ⟶ G) : Prop :=
  IsClosedImmersion i.hom.hom.left ∧
  HigherBSymplecticUnipotentSourceR57.IsTorus K T ∧
  ∀ (T' : Grp (Over (Spec (CommRingCat.of K)))) (j : T' ⟶ G),
    IsClosedImmersion j.hom.hom.left →
    HigherBSymplecticUnipotentSourceR57.IsTorus K T' →
      ∀ f : T ⟶ T', f ≫ j = i → IsIso f

/-- The original common dual dictionary. All structural identifications are
explicit: this structure is not an arbitrary admissibility or interpretation
token, and no inhabitant for a freely chosen root datum is asserted. -/
structure CommonDualDictionary (D₀ D₁ D₀star D₁star : Model F K)
    [IsCommMonObj (Gm K).X] (c : UnitCoordinates K)
    (T₀ T₀star : Grp (Over (Spec (CommRingCat.of K))))
    [IsCommMonObj T₀.X] [IsCommMonObj T₀star.X]
    (i₀ : T₀ ⟶ D₀.M) (i₀star : T₀star ⟶ D₀star.M)
    (I J : Type) [Finite I] [Finite J] (p : ℕ) where
  primal : CommonParabolics D₀ D₁
  dual : CommonParabolics D₀star D₁star
  primalLeviReductive : Reductive K D₀.M
  dualLeviReductive : Reductive K D₀star.M
  primalTorus : MaximalTorus (i₀ ≫ D₀.iM ≫ D₀.iP)
  dualTorus : MaximalTorus (i₀star ≫ D₀star.iM ≫ D₀star.iP)
  sigmaT : End T₀
  sigmaTstar : End T₀star
  stableT : sigmaT ≫ i₀ = i₀ ≫ D₀.sigmaM
  stableTstar : sigmaTstar ≫ i₀star = i₀star ≫ D₀star.sigmaM
  roots : DualRootData c (i₀ ≫ D₀.iM ≫ D₀.iP)
    (i₀star ≫ D₀star.iM ≫ D₀star.iP) I J
  frobeniusTranspose : ∀ chi : Characters K T₀,
    roots.delta (Additive.ofMul (sigmaT ≫ Additive.toMul chi)) =
      Additive.ofMul (Additive.toMul (roots.delta chi) ≫ sigmaTstar)
  firstParabolics : ∀ a : I,
    RootIn (roots.primal.groups a) D₀.iP ↔
      RootIn (roots.dual.groups (roots.roots a)) D₀star.iP
  secondParabolics : ∀ a : I,
    RootIn (roots.primal.groups a) (D₁.iP ≫ primal.upper.hom) ↔
      RootIn (roots.dual.groups (roots.roots a)) (D₁star.iP ≫ dual.upper.hom)
  commonLevi : ∀ a : I,
    RootIn (roots.primal.groups a) (D₀.iM ≫ D₀.iP) ↔
      RootIn (roots.dual.groups (roots.roots a)) (D₀star.iM ≫ D₀star.iP)
  tori : TorusFamily F K i₀ i₀star D₀.sigmaM D₀star.sigmaM roots.delta p

/-- Prime-to-p finite order, the actual semisimple domain over the finite-field
algebraic closure. This is not a selected-series or character conclusion. -/
def PrimeToPSemisimple {D : Model F K} (p : ℕ)
    (s : fixedPoints K D.sigmaM) : Prop :=
  ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ s^n = 1

/-- The original stronger full centralizer containment, on EVERY test scheme.
It implies the connected-containment hypothesis used in BDR Remark 6.7;
geometric-point centralizer containment alone is not substituted here. -/
def FullCentralizerInLevi (D : Model F K) (s : fixedPoints K D.sigmaM) : Prop :=
  ∀ (X : Over (Spec (CommRingCat.of K))) (g : X ⟶ D.G.X),
    g * (baseMap K X ≫ s.val ≫ (D.iM ≫ D.iP).hom.hom) =
        (baseMap K X ≫ s.val ≫ (D.iM ≫ D.iP).hom.hom) * g →
      ∃ m : X ⟶ D.M.X, m ≫ (D.iM ≫ D.iP).hom.hom = g

/-- The second finite normal trace in the SAME first-model point coordinates. -/
def secondNormalTrace {p : ℕ} (P : PublishedSource (F := F) (K := K))
    (C : PublishedCompactSupport K p) (D₀ D₁ : Model F K)
    (A : CommonParabolics D₀ D₁)
    (Q₁ : QuotientData K D₁.G D₁.U (D₁.iU ≫ D₁.iP))
    (ell : CoefficientPrime p) : fixedPoints K D₀.sigma × fixedPoints K D₀.sigmaM → ℂ :=
  fun x => eulerTrace C (P.variety D₁ Q₁) ell (P.action D₁ Q₁)
    (A.upperFixed.symm x.1, A.lowerFixed.symm x.2)

/-- Finite enumeration of the literal torus-occurrence series, with no new
independent membership predicate or chosen finite subset. -/
def seriesFinset (P : PublishedSource (F := F) (K := K))
    [IsCommMonObj (Gm K).X] (c : UnitCoordinates K) (p : ℕ)
    (j : RootsOfUnityIdentification K p)
    (D₀ D₁ D₀star D₁star : Model F K)
    (T₀ T₀star : Grp (Over (Spec (CommRingCat.of K))))
    [IsCommMonObj T₀.X] [IsCommMonObj T₀star.X]
    (i₀ : T₀ ⟶ D₀.M) (i₀star : T₀star ⟶ D₀star.M)
    (I J : Type) [Finite I] [Finite J]
    (D : CommonDualDictionary D₀ D₁ D₀star D₁star c T₀ T₀star i₀ i₀star I J p)
    (s : fixedPoints K D₀star.sigmaM) : Finset (Irr (fixedPoints K D₀.sigmaM)) := by
  classical
  letI : Fintype (Irr (fixedPoints K D₀.sigmaM)) := Fintype.ofFinite _
  exact @Finset.filter (Irr (fixedPoints K D₀.sigmaM))
    (rationalSeries P c p j D.roots.delta D.tori s)
    (fun beta => Classical.propDecidable
      (rationalSeries P c p j D.roots.delta D.tori s beta)) Finset.univ

/-- BDR 6.5 / 6.7 at ONE designated original construction and dictionary.
The sign is the parity of the dimensions of the two ACTUAL Y varieties.
Tate twist is omitted only after restricting to this finite geometric normal
action in characteristic zero. This is a proposed precise source proposition,
not an inhabitant or an original hRadical assumption in disguise: no selected
beta, original chi, full actor, desired matched pair or contraction is a field. -/
def NormalComparisonInput (P : PublishedSource (F := F) (K := K))
    {p : ℕ} (C : PublishedCompactSupport K p)
    [IsCommMonObj (Gm K).X] (c : UnitCoordinates K)
    (j : RootsOfUnityIdentification K p)
    (D₀ D₁ D₀star D₁star : Model F K)
    (T₀ T₀star : Grp (Over (Spec (CommRingCat.of K))))
    [IsCommMonObj T₀.X] [IsCommMonObj T₀star.X]
    (i₀ : T₀ ⟶ D₀.M) (i₀star : T₀star ⟶ D₀star.M)
    (I J : Type) [Finite I] [Finite J]
    (D : CommonDualDictionary D₀ D₁ D₀star D₁star c T₀ T₀star i₀ i₀star I J p)
    (s : fixedPoints K D₀star.sigmaM)
    (Q₀ : QuotientData K D₀.G D₀.U (D₀.iU ≫ D₀.iP))
    (Q₁ : QuotientData K D₁.G D₁.U (D₁.iU ≫ D₁.iP)) : Prop :=
  IsAlgClosed K → Algebra.IsAlgebraic F K → p.Prime → CharP K p →
  ConstructionInput P → OrdinaryInput P C →
  PrimeToPSemisimple p s → FullCentralizerInLevi D₀star s →
  ∀ (ell : CoefficientPrime p) (d₀ d₁ : ℕ),
    topologicalKrullDim (P.variety D₀ Q₀).obj.left = (d₀ : WithBot ℕ∞) →
    topologicalKrullDim (P.variety D₁ Q₁).obj.left = (d₁ : WithBot ℕ∞) →
      let E := seriesFinset P c p j D₀ D₁ D₀star D₁star T₀ T₀star i₀ i₀star I J D s
      EvenDNormalSeriesProjectionR57.rightProjection E
          (eulerTrace C (P.variety D₀ Q₀) ell (P.action D₀ Q₀)) =
        fun x => (-1 : ℂ)^(d₀+d₁) *
          EvenDNormalSeriesProjectionR57.rightProjection E
            (secondNormalTrace P C D₀ D₁ D.primal Q₁ ell) x

end Feit.OriginalBDRDesignatedSourceR57
