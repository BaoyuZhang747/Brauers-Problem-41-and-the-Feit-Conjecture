import Feit.EvenDOriginalBDRLocusR57
import Feit.HomogeneousLangTranslationActionR8
import Feit.CompactSupportIsomorphismR8

/-! SAME-Q normal-action transport for the original BDR attachment.
The actual model, its image/intersection quotients, literal normalizer squares
and existing regularity are retained. The isomorphism, its equivariance and
normal Euler-trace comparison with the prescribed Y are conclusions.
This is the product-locus attachment needed on each side of BDR; it does not
construct either original parabolic/root/dual dictionary or the BDR clause.
No arbitrary action-equivalence or trace-equality premise is introduced. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalBDRNormalTraceR57
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open GroupSchemeFixedPointActionR8 GeneralReductiveDLSourceR57
open HomogeneousLangFiberR8 HomogeneousQuotientTranslationsR8
open ClassicalCompactSupportInterfaceR8

local instance overFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Over (Spec (CommRingCat.of K))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of K)))) where
  out _ := inferInstance

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]

def lowerPoint (D : Model F K) :
    fixedPoints K D.sigmaM →* (base K ⟶ D.G.X) where
  toFun m := m.val ≫ (D.iM ≫ D.iP).hom.hom
  map_one' := MonObj.one_comp _
  map_mul' m n := MonObj.mul_comp m.val n.val _

theorem lowerPoint_fixed (D : Model F K) (m : fixedPoints K D.sigmaM) :
    lowerPoint D m ≫ D.sigma.hom.hom = lowerPoint D m := by
  have hs : D.sigmaM.hom.hom ≫ (D.iM ≫ D.iP).hom.hom =
      (D.iM ≫ D.iP).hom.hom ≫ D.sigma.hom.hom :=
    congrArg (fun z : D.M ⟶ D.G => z.hom.hom) D.stableLevi
  have hm : m.val ≫ D.sigmaM.hom.hom = m.val := m.property
  change (m.val ≫ (D.iM ≫ D.iP).hom.hom) ≫ D.sigma.hom.hom =
    m.val ≫ (D.iM ≫ D.iP).hom.hom
  rw [Category.assoc, ← hs, ← Category.assoc, hm]

private theorem cover_cancel_over
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    {B : Scheme.{0}} {X Y Z : Over B} (c : X ⟶ Y)
    (hc : AlgebraicFppfBackgroundR56.Fppf c.left)
    (a b : Y ⟶ Z) (hab : c ≫ a = c ≫ b) : a = b := by
  have hs : pullback.fst c.left c.left ≫ (c.left ≫ a.left) =
      pullback.snd c.left c.left ≫ (c.left ≫ a.left) := by
    rw [← Category.assoc, pullback.condition, Category.assoc]
  obtain ⟨h,hh,hu⟩ := hDescent c.left hc (c.left ≫ a.left) hs
  have hab' : c.left ≫ a.left = c.left ≫ b.left :=
    congrArg (fun f : X ⟶ Z => f.left) hab
  apply Over.OverMorphism.ext
  exact (hu a.left rfl).trans (hu b.left hab'.symm).symm

private theorem mono_over_of_preimmersion {B : Scheme.{0}} {X Y : Over B}
    (f : X ⟶ Y) (hf : IsPreimmersion f.left) : Mono f := by
  letI := hf
  letI : Mono f.left := inferInstance
  constructor
  intro Z a b hab
  apply Over.OverMorphism.ext
  apply (cancel_mono f.left).mp
  exact congrArg (fun g : Z ⟶ Y => g.left) hab

private theorem conjugates_of_square {C : Type*} [Category C] {X Y : C}
    (e : X ≅ Y) (a : Aut X) (b : Aut Y)
    (h : a.hom ≫ e.hom = e.hom ≫ b.hom) :
    (Aut.autMulEquivOfIso e) a = b := by
  apply Aut.ext
  change e.inv ≫ a.hom ≫ e.hom = b.hom
  rw [h, ← Category.assoc, e.inv_hom_id, Category.id_comp]

variable (D : Model F K)
  (Q : QuotientData K D.G D.U (D.iU ≫ D.iP))
  (R : QuotientData K D.G D.J D.j)
  (P : QuotientData K D.G (pullback (D.iU ≫ D.iP) D.j)
    (pullback.fst (D.iU ≫ D.iP) D.j ≫ (D.iU ≫ D.iP)))

local notation "O" => HomogeneousQuotientIntersectionMapR8.orbit K (D.iU ≫ D.iP) D.j Q R P
local notation "X" => locus K Q R D.sigma D.step D.imageFactorization.symm O
local notation "q" => toQuotient K Q R D.sigma D.step D.imageFactorization.symm O

variable (cU : fixedPoints K D.sigmaM → Aut D.U)
  (cJ : fixedPoints K D.sigmaM → Aut D.J)
  (hcU : ∀ m, Normalizes K (i := D.iU ≫ D.iP) (lowerPoint D m) (cU m).hom)
  (hcJ : ∀ m, Normalizes K (i := D.j) (lowerPoint D m) (cJ m).hom)

/-- The existing literal normal translation action on this SAME locus. -/
def modelAction : (fixedPoints K D.sigma × fixedPoints K D.sigmaM) →* Aut X :=
  HomogeneousLangTranslationActionR8.action K (D.iU ≫ D.iP) D.j Q R P O
    (HomogeneousQuotientIntersectionMapR8.orbit_square K (D.iU ≫ D.iP) D.j Q R P)
    D.sigma D.step D.imageFactorization.symm
    (GroupSchemeFixedPointActionR8.inclusion K D.sigma) (lowerPoint D)
    cU cJ hcU hcJ (GroupSchemeFixedPointActionR8.inclusion_fixed K D.sigma)
    (lowerPoint_fixed D)

local notation "A" => modelAction D Q R P cU cJ hcU hcJ
variable [IsAlgClosed K] [Algebra.IsAlgebraic F K]

/-- Equivariance follows after the SAME two quotient base changes and
registered descent uniqueness. No global representative is supplied. -/
theorem model_action_iso
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement K)
    (S : PublishedSource (F := F) (K := K)) (hSource : ConstructionInput S) :
    ∃ e : X ≅ (S.variety D Q).obj,
      e.hom ≫ S.projection D Q = q ∧
      ∀ x, (A x).hom ≫ e.hom = e.hom ≫ (S.action D Q x).hom := by
  obtain ⟨e,he⟩ := EvenDOriginalBDRLocusR57.model_locus_iso
    hBackground hDescent hOrbit D Q R P S hSource
  have hs := hSource inferInstance inferInstance D Q
  letI : Mono (S.projection D Q) := mono_over_of_preimmersion _ hs.1
  obtain ⟨T',c,g,h,u,v,hc,hft,hq,hp,hfactor⟩ :=
    EvenDTrialityLangFppfLiftsR56.locally_fppf_lifted_locus K
      (D.iU ≫ D.iP) D.j Q R P D.sigma D.step D.imageFactorization.symm
      hBackground D.reductive.1.1 X (𝟙 X)
  have hq' : c ≫ q = g ≫ Q.quotientMap := by
    simpa only [Category.comp_id] using hq
  have hy : (c ≫ e.hom) ≫ S.projection D Q = g ≫ Q.quotientMap := by
    rw [Category.assoc, he]
    exact hq'
  refine ⟨e,he,?_⟩
  rintro ⟨n,m⟩
  have hn := HomogeneousLangTranslationActionR8.action_on_lift K
    (D.iU ≫ D.iP) D.j Q R P O
    (HomogeneousQuotientIntersectionMapR8.orbit_square K (D.iU ≫ D.iP) D.j Q R P)
    D.sigma D.step D.imageFactorization.symm
    (GroupSchemeFixedPointActionR8.inclusion K D.sigma) (lowerPoint D)
    cU cJ hcU hcJ (GroupSchemeFixedPointActionR8.inclusion_fixed K D.sigma)
    (lowerPoint_fixed D) n m T' c g hq'
  have hp := hs.2.2.2 T' (c ≫ e.hom) g hy n m
  apply (cancel_mono (S.projection D Q)).mp
  apply cover_cancel_over hDescent c hc
  have hjoin : (c ≫ (A (n,m)).hom) ≫ q =
      ((c ≫ e.hom) ≫ (S.action D Q (n,m)).hom) ≫ S.projection D Q :=
    hn.trans hp.symm
  simp only [Category.assoc, he]
  change c ≫ (A (n,m)).hom ≫ q =
    c ≫ e.hom ≫ (S.action D Q (n,m)).hom ≫ S.projection D Q
  simpa only [Category.assoc] using hjoin

/-- Existing regularity of the exact raw product locus, with no new choice. -/
def modelGeometry (hft : LocallyOfFiniteType (X).hom) (hqc : QuasiCompact (X).hom)
    (hd : IsClosedImmersion (pullback.diagonal (X).hom)) : Geometry K where
  obj := X
  locallyOfFiniteType := hft
  quasiCompact := hqc
  closedDiagonal := hd

/-- SAME fixed C and coefficient prime: the normal-product Euler functions
agree on this actual locus and the prescribed Y. This is the source-side
attachment for BDR, not the comparison between the two parabolics. -/
theorem model_normal_trace
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement K)
    (S : PublishedSource (F := F) (K := K)) (hSource : ConstructionInput S)
    (hft : LocallyOfFiniteType (X).hom) (hqc : QuasiCompact (X).hom)
    (hd : IsClosedImmersion (pullback.diagonal (X).hom))
    {p : ℕ} [CharP K p] (hp : p.Prime) (C : PublishedCompactSupport K p)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (ell : CoefficientPrime p) :
    eulerTrace C (modelGeometry D Q R P hft hqc hd) ell A =
      eulerTrace C (S.variety D Q) ell (S.action D Q) := by
  obtain ⟨e,he,ha⟩ := model_action_iso D Q R P cU cJ hcU hcJ
    hBackground hDescent hOrbit S hSource
  have hconj : ∀ x, (Aut.autMulEquivOfIso e) (A x) = S.action D Q x :=
    fun x => conjugates_of_square e (A x) (S.action D Q x) (ha x)
  funext x
  exact CompactSupportIsomorphismR8.eulerTrace_isomorphism hp C hSupport hIso
    (modelGeometry D Q R P hft hqc hd) (S.variety D Q)
    ell e A (S.action D Q) (MonoidHom.id _) hconj x

end Feit.EvenDOriginalBDRNormalTraceR57
