import Feit.IrrGaloisActions
import Feit.OverPullbacksR8
import Feit.GeneralLinearAffineGroupR6
import Feit.FiniteModelSteinbergR11
import Feit.AlgebraicFppfBackgroundR56
import Feit.ClassicalCompactSupportInterfaceR8
import Feit.FiniteBimoduleContractionR8

/-! SOURCE-INTERFACE PROPOSAL ONLY. No inhabitant, axiom or application.

This is the connected general-reductive domain of BDR 2.D--E, not a
widening of the existing special-linear BlockDatum source. All geometric
predicates below are concrete: a unitriangular closed matrix embedding,
normality on all test schemes, maximality among connected reduced normal
unipotent subgroups, and universal closedness of the actual quotient.
These are definitions; no reductive-group or quotient theory is rebuilt.

PublishedSource means ONE designated published construction, including its
prescribed Y_U and R. Its universal construction and ordinary-definition
clauses are separate. A caller must identify its original G/F/P/U/M/Q,
fixed-point groups and prescribed R with this exact model. That original
interpretation is INTERNAL, not provided by this record or its clauses.
The existing source registration and SL-only clause are not changed here.
Independent source/reference, native/own and explicit registration gates
are required before use. Radical/BDR series comparison remains separate. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GeneralReductiveDLSourceR57
open AlgebraicHomogeneousQuotientStatementR8 AlgebraicSchemeActionR8
open GroupSchemeFixedPointActionR8 ClassicalCompactSupportInterfaceR8

local instance overFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Over (Spec (CommRingCat.of K))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

/-- An affine connected group variety over the algebraically closed field.
Reduced finite-type group schemes over that perfect field are smooth.
The source interpretation uses this standard equivalence, not a new lemma. -/
def ConnectedGroupVariety (K : Type) [Field K]
    (G : Grp (Over (Spec (CommRingCat.of K)))) : Prop :=
  LocallyOfFiniteType G.X.hom ∧ QuasiCompact G.X.hom ∧
    IsAffine G.X.left ∧ IsReduced G.X.left ∧ ConnectedSpace G.X.left

/-- Milne 14.5(b): an actual closed embedding into the unitriangular
matrix group. The equations are imposed on every affine test algebra. -/
def Unipotent (K : Type) [Field K]
    (G : Grp (Over (Spec (CommRingCat.of K)))) : Prop :=
  ∃ n : ℕ, ∃ rho : G ⟶ GeneralLinearAffineGroupR6.generalLinearGroup K (Fin n),
    IsClosedImmersion rho.hom.hom.left ∧
    ∀ (A : CommAlgCat K) (g : (algSpec (CommRingCat.of K)).obj (op A) ⟶ G.X),
      let x := GeneralLinearAffineGroupR6.pointEquiv K (Fin n) A (g ≫ rho.hom.hom)
      (∀ i : Fin n, x i i = 1) ∧ (∀ i j : Fin n, j < i → x i j = 0)

/-- Scheme normality, with no restriction to geometric points. -/
def NormalIn {K : Type} [Field K]
    {G H : Grp (Over (Spec (CommRingCat.of K)))} (i : H ⟶ G) : Prop :=
  ∀ (T : Over (Spec (CommRingCat.of K))) (g : T ⟶ G.X) (h : T ⟶ H.X),
    ∃ h' : T ⟶ H.X, h' ≫ i.hom.hom = g * (h ≫ i.hom.hom) * g⁻¹

/-- Over the algebraically closed field, reductivity says precisely that
the connected normal unipotent radical is trivial (Milne 19.11). -/
def Reductive (K : Type) [Field K]
    (G : Grp (Over (Spec (CommRingCat.of K)))) : Prop :=
  ConnectedGroupVariety K G ∧
  ∀ (H : Grp (Over (Spec (CommRingCat.of K)))) (i : H ⟶ G),
    IsClosedImmersion i.hom.hom.left → ConnectedGroupVariety K H →
    Unipotent K H → NormalIn i →
      ∀ (T : Over (Spec (CommRingCat.of K))) (h : T ⟶ H.X), h ≫ i.hom.hom = 1

/-- The full maximal connected normal unipotent subgroup, on the SAME
specified inclusion. No radical is chosen from an unrelated group. -/
def IsUnipotentRadical {K : Type} [Field K]
    {P U : Grp (Over (Spec (CommRingCat.of K)))} (i : U ⟶ P) : Prop :=
  IsClosedImmersion i.hom.hom.left ∧ ConnectedGroupVariety K U ∧
  Unipotent K U ∧ NormalIn i ∧
  ∀ (H : Grp (Over (Spec (CommRingCat.of K)))) (j : H ⟶ P),
    IsClosedImmersion j.hom.hom.left → ConnectedGroupVariety K H →
    Unipotent K H → NormalIn j → ∃ h : H ⟶ U, h ≫ i = j

/-- Universal closedness of the actual structural map. QuotientData
already supplies finite type and separatedness, so this means properness. -/
def CompleteQuotient {K : Type} [Field K]
    (Q : Over (Spec (CommRingCat.of K))) : Prop :=
  ∀ (T : Scheme.{0}) (t : T ⟶ Spec (CommRingCat.of K)),
    IsClosedMap (pullback.snd Q.hom t : pullback Q.hom t ⟶ T)

/-- Actual connected general-parabolic data. U and P are not required
to be F-stable. J is the full schematic F-image of U, with its own carrier. -/
structure Model (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K] where
  G : Grp (Over (Spec (CommRingCat.of K)))
  P : Grp (Over (Spec (CommRingCat.of K)))
  U : Grp (Over (Spec (CommRingCat.of K)))
  M : Grp (Over (Spec (CommRingCat.of K)))
  J : Grp (Over (Spec (CommRingCat.of K)))
  iP : P ⟶ G
  iU : U ⟶ P
  iM : M ⟶ P
  sigma : End G
  sigmaM : End M
  j : J ⟶ G
  step : U ⟶ J
  reductive : Reductive K G
  parabolicVariety : ConnectedGroupVariety K P
  leviVariety : ConnectedGroupVariety K M
  closedP : IsClosedImmersion iP.hom.hom.left
  closedM : IsClosedImmersion iM.hom.hom.left
  parabolicQuotient : QuotientData K G P iP
  complete : CompleteQuotient parabolicQuotient.quotient
  radical : IsUnipotentRadical iU
  leviProduct : U.X ⨯ M.X ≅ P.X
  leviProduct_apply : ∀ (T : Over (Spec (CommRingCat.of K)))
    (u : T ⟶ U.X) (m : T ⟶ M.X),
    prod.lift u m ≫ leviProduct.hom = (u ≫ iU.hom.hom) * (m ≫ iM.hom.hom)
  positiveFrobenius : FiniteModelSteinbergR11.Domain F K G sigma
  stableLevi : sigmaM ≫ iM ≫ iP = iM ≫ iP ≫ sigma
  closedImage : IsClosedImmersion j.hom.hom.left
  imageFactorization : step ≫ j = iU ≫ iP ≫ sigma
  imageIdeal : j.hom.hom.left.ker = (iU ≫ iP ≫ sigma).hom.hom.left.ker
  finiteUpper : Finite (fixedPoints K sigma)
  finiteLower : Finite (fixedPoints K sigmaM)

attribute [instance] Model.finiteUpper Model.finiteLower

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- The fixed published construction; these are data, not arbitrary desired
Euler functions. ConstructionInput and OrdinaryInput express its exact
universal source laws. No selected original character or signed result occurs. -/
structure PublishedSource where
  variety : ∀ (D : Model F K) (Q : QuotientData K D.G D.U (D.iU ≫ D.iP)), Geometry K
  projection : ∀ (D : Model F K) (Q : QuotientData K D.G D.U (D.iU ≫ D.iP)),
    (variety D Q).obj ⟶ Q.quotient
  action : ∀ (D : Model F K) (Q : QuotientData K D.G D.U (D.iU ≫ D.iP)),
    (fixedPoints K D.sigma × fixedPoints K D.sigmaM) →* Aut (variety D Q).obj
  induction : ∀ D : Model F K,
    ((fixedPoints K D.sigmaM → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (fixedPoints K D.sigma → cyclotomicClosure))

/-- ED51-S10 / BDR 2.E: the prescribed reduced DL variety represents the
exact fppf-local Lang condition, with literal normal-left/inverse-right
action. The source-domain hypotheses cannot disappear as unused binders. -/
def ConstructionInput (S : PublishedSource (F := F) (K := K)) : Prop :=
  IsAlgClosed K → Algebra.IsAlgebraic F K →
  ∀ (D : Model F K) (Q : QuotientData K D.G D.U (D.iU ≫ D.iP)),
    IsPreimmersion (S.projection D Q).left ∧
    IsReduced (S.variety D Q).obj.left ∧
    (∀ (T : Over (Spec (CommRingCat.of K))) (x : T ⟶ Q.quotient),
      (∃! y : T ⟶ (S.variety D Q).obj, y ≫ S.projection D Q = x) ↔
      ∃ T' : Over (Spec (CommRingCat.of K)), ∃ e : T' ⟶ T,
      ∃ g : T' ⟶ D.G.X, ∃ u : T' ⟶ D.U.X, ∃ v : T' ⟶ D.J.X,
        AlgebraicFppfBackgroundR56.Fppf e.left ∧ e ≫ x = g ≫ Q.quotientMap ∧
        g⁻¹ * (g ≫ D.sigma.hom.hom) =
          (u ≫ (D.iU ≫ D.iP).hom.hom) * (v ≫ D.j.hom.hom)) ∧
    (∀ (T : Over (Spec (CommRingCat.of K))) (y : T ⟶ (S.variety D Q).obj)
      (g : T ⟶ D.G.X) (hy : y ≫ S.projection D Q = g ≫ Q.quotientMap)
      (n : fixedPoints K D.sigma) (m : fixedPoints K D.sigmaM),
      y ≫ (S.action D Q (n,m)).hom ≫ S.projection D Q =
        ((baseMap K T ≫ (n : base K ⟶ D.G.X)) * g *
          (baseMap K T ≫ (m : base K ⟶ D.M.X) ≫ (D.iM ≫ D.iP).hom.hom)⁻¹) ≫
            Q.quotientMap)

/-- ED51-S11 / BDR equation (2.1), on ONE fixed H_c construction and
the prescribed R of the same full general-parabolic model. -/
def OrdinaryInput {p : ℕ} (S : PublishedSource (F := F) (K := K))
    (C : PublishedCompactSupport K p) : Prop :=
  IsAlgClosed K → Algebra.IsAlgebraic F K → p.Prime → CharP K p →
  ∀ (D : Model F K) (Q : QuotientData K D.G D.U (D.iU ≫ D.iP))
    (ell : CoefficientPrime p) (beta : Irr (fixedPoints K D.sigmaM))
    (n : fixedPoints K D.sigma),
      FiniteBimoduleContractionR8.contract
        (eulerTrace C (S.variety D Q) ell (S.action D Q))
        (beta : fixedPoints K D.sigmaM → ℂ) n =
          (S.induction D beta.closureValue n : ℂ)

end Feit.GeneralReductiveDLSourceR57
