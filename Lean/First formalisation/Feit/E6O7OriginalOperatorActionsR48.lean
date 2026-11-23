import Feit.E6O7OriginalLowerSeriesR48
import Feit.E6O7OriginalOperatorCoordinatesR45

/-! The ordinary chosen-Levi operator is the SAME reindexed operator used
by the original E6 caller. Its domain covariance and coefficient Galois
compatibility follow from the corresponding original source equations.
The already constructed lower-equivalence square and normal embedding
supply the coordinate change; no actor-coordinate output is a premise.
This is ordinary Deligne-Lusztig source transport, separate from the
normal-only cohomological comparison and the eventual matched conclusion. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7OriginalOperatorActionsR48
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12
open RegularSemilinearExtensionR8 E6O8DualNormalizerR44 VirtualFiberProduct
open E6O7AlgebraicSeriesPairR45 E6O7OriginalLowerActionR45
variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  {V E X : Type} [Group V] [Finite V] [Group E] [Finite E]
  (rho : E →* MulAut V) [MulAction (Extension rho) X]
  (Dlevi : LeviImages k G (X := X)) (x : X)
  (representative : Extension rho → End G)
  (himage : ∀ a y, (Dlevi.inclusion (a • y)).hom.hom.left.ker =
    (Dlevi.inclusion y ≫ representative a).hom.hom.left.ker)
  [Mono (Dlevi.inclusion x).hom.hom]
  (F : End G) (FL : End (Dlevi.group x))
  (hFL : FL ≫ Dlevi.inclusion x = Dlevi.inclusion x ≫ F)
  (hcomm : ∀ a, representative a ≫ F = F ≫ representative a)
  (j : fixedPoints k F →* V)
  (c : V →* MulAut (fixedPoints k F))
  (b : E →* MulAut (fixedPoints k F))
  (hj : Function.Injective j)
  (hc : ∀ v n, j (c v n) = v * j n * v⁻¹)
  (hb : ∀ e n, j (b e n) = rho e (j n))
  (hupper : ∀ a n, (action j c rho b hj hc hb a n).val =
    pointEnd k (representative a) n.val)
  (series : Set (Irr (fixedPoints k FL)))

/- A name for the exact constructed lower action keeps its factory out
of the dual-normalizer parameter telescope. The caller supplies rfl. -/
variable (lower0 : MulAction.stabilizer (Extension rho) x →* MulAut (fixedPoints k FL))
  (hlower0 : lower0 = lowerAction k G Dlevi x representative himage
    F FL hFL hcomm (action j c rho b hj hc hb) hupper)

variable {Greg Lreg : Grp (Over (Spec (CommRingCat.of k)))}
  (ireg : G ⟶ Greg) (iLreg : Lreg ⟶ Greg)
  (regularPoints : V →* (base k ⟶ Greg.X))
  (hregular : ∀ n, regularPoints (j n) = pointMap k ireg n.val)
  (regularLevi : Subgroup V)
  (hRegularLevi : ∀ v, v ∈ regularLevi ↔ ∃ z : base k ⟶ Lreg.X,
    regularPoints v = pointMap k iLreg z)
  (hAlgebraicIntersection : ∀ n : base k ⟶ G.X,
    (∃ z : base k ⟶ Lreg.X, pointMap k ireg n = pointMap k iLreg z) ↔
      ∃ z : base k ⟶ (Dlevi.group x).X, n = pointMap k (Dlevi.inclusion x) z)
  (hLP : ∀ l ∈ regularLevi, (SemidirectProduct.inl l : Extension rho) ∈ (pairStabilizer x lower0 series))
  {D S Q Qstar : Type} [Group D] [Group S] [Group Q] [Group Qstar]
  (q : normalPair rho (pairStabilizer x lower0 series) j.range →* Q)
  (hq : q.ker = regularLevi.comap (normalPair rho (pairStabilizer x lower0 series) j.range).subtype)
  (iDual : D →* S) (Lstar : Subgroup D) (s : S)
  (qstar : D →* Qstar) (hqstar : qstar.ker = Lstar)
  (dual : Q →* Qstar) (hfaithful : Function.Injective dual)
  (hcentral : (Subgroup.centralizer ({s} : Set S)).comap iDual ≤ Lstar)
  (htransport : ∀ n : normalPair rho (pairStabilizer x lower0 series) j.range, ∃ d : D,
    dual (q n) = qstar d ∧ ∃ l : Lstar,
      iDual d * s * (iDual d)⁻¹ = iDual l.val * s * (iDual l.val)⁻¹)
  (chi : Irr (fixedPoints k F))

local notation "A" => E6O8OriginalFullActorR44.actor j c rho b hj hc hb chi
local notation "N" => E6O8OriginalFullActorR44.normal j c rho b hj hc hb chi
local notation "B" => Subgroup.subgroupOf (pairStabilizer x lower0 series) A
local notation "M" => Subgroup.subgroupOf N B
local notation "eM" => E6O7OriginalLowerCoordinatesR45.lowerEquiv
  k (Dlevi.inclusion x) ireg iLreg FL F hFL j regularPoints hregular regularLevi
  hRegularLevi hAlgebraicIntersection rho (pairStabilizer x lower0 series) hLP q hq iDual Lstar s qstar hqstar
  dual hfaithful hcentral htransport c b hj hc hb chi

local notation "eN" => E6O8OriginalFullActorR44.normalEquiv j c rho b hj hc hb chi
variable [Finite (fixedPoints k F)] [Finite (fixedPoints k FL)]

variable (Rsource : (fixedPoints k FL → cyclotomicClosure) →ₗ[cyclotomicClosure]
  (fixedPoints k F → cyclotomicClosure))
local notation "Ractual" => E6O7OriginalOperatorCoordinatesR45.originalOperator
  k (Dlevi.inclusion x) ireg iLreg FL F hFL j regularPoints hregular regularLevi
  hRegularLevi hAlgebraicIntersection rho (pairStabilizer x lower0 series) hLP q hq
  iDual Lstar s qstar hqstar dual hfaithful hcentral htransport c b hj hc hb chi Rsource

private theorem source_coefficient (theta : Irr M) :
    (fun m => theta.closureValue (eM m)) = (pullbackIrr eM theta).closureValue := by
  funext m
  apply Subtype.ext
  simp only [Irr.closureValue_coe, pullbackIrr_apply]

include hlower0 in
/-- Original ordinary-operator covariance in the actual actor coordinates. -/
theorem original_covariance
    (hSource : ∀ (a : B) (theta : Irr (fixedPoints k FL)), theta ∈ series →
      ∀ n : fixedPoints k F,
      Rsource (Irr.domainConjugate
        (lower0 ⟨a.val.val, pair_le_levi x lower0 series a.property⟩) theta).closureValue n =
        Rsource theta.closureValue (action j c rho b hj hc hb a.val.val n))
    (a : B) (theta : Irr M) (htheta : pullbackIrr eM theta ∈ series) (n : N) :
    Ractual (Irr.domainConjugate (conjugationAction M a) theta).closureValue n =
      Ractual theta.closureValue (conjugationAction N a.val n) := by
  have hcoeff : (fun m =>
      (Irr.domainConjugate (conjugationAction M a) theta).closureValue (eM m)) =
      (Irr.domainConjugate
        (lower0 ⟨a.val.val, pair_le_levi x lower0 series a.property⟩)
        (pullbackIrr eM theta)).closureValue := by
    funext m
    apply Subtype.ext
    simp only [Irr.closureValue_coe, Irr.domainConjugate_apply, pullbackIrr_apply]
    exact congrArg theta (E6O7OriginalLowerSeriesR48.lower_equiv_conjugation
      k G rho Dlevi x representative himage F FL hFL hcomm j c b hj hc hb hupper
      series lower0 hlower0 ireg iLreg regularPoints hregular regularLevi
      hRegularLevi hAlgebraicIntersection hLP q hq iDual Lstar s qstar hqstar
      dual hfaithful hcentral htransport chi a m).symm
  have hn : (eN).symm (conjugationAction N a.val n) =
      action j c rho b hj hc hb a.val.val ((eN).symm n) := by
    have hh := E6O8OriginalFullActorR44.normal_conjugation
      j c rho b hj hc hb chi a.val ((eN).symm n)
    rw [MulEquiv.apply_symm_apply] at hh
    simpa only [MulEquiv.symm_apply_apply] using congrArg (eN).symm hh
  change Rsource (fun m =>
      (Irr.domainConjugate (conjugationAction M a) theta).closureValue (eM m))
      ((eN).symm n) =
    Rsource (fun m => theta.closureValue (eM m))
      ((eN).symm (conjugationAction N a.val n))
  rw [hcoeff, source_coefficient, hn]
  exact hSource a (pullbackIrr eM theta) htheta ((eN).symm n)

/-- Coefficient Galois compatibility for the SAME original ordinary operator. -/
theorem original_galois
    (hSource : ∀ (theta : Irr (fixedPoints k FL)), theta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : fixedPoints k F),
      Rsource (fun m => tau (theta.closureValue m)) n = tau (Rsource theta.closureValue n))
    (theta : Irr M) (htheta : pullbackIrr eM theta ∈ series)
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : N) :
    Ractual (fun m => tau (theta.closureValue m)) n = tau (Ractual theta.closureValue n) := by
  have hcoeff : (fun m => tau (theta.closureValue (eM m))) =
      (fun m => tau ((pullbackIrr eM theta).closureValue m)) := by
    funext m
    congr 1
    apply Subtype.ext
    simp only [Irr.closureValue_coe, pullbackIrr_apply]
  change Rsource (fun m => tau (theta.closureValue (eM m))) ((eN).symm n) =
    tau (Rsource (fun m => theta.closureValue (eM m)) ((eN).symm n))
  rw [hcoeff, source_coefficient]
  exact hSource (pullbackIrr eM theta) htheta tau ((eN).symm n)

end Feit.E6O7OriginalOperatorActionsR48
