import Feit.E6O7OriginalLowerActionR45
import Feit.E6O7OriginalLowerCoordinatesR45
import Feit.IrrGaloisActions

/-! The actor-level series premise in the original E6 O8 caller follows
from its literal algebraic pair stabilizer. The constructed lower action
and the constructed lower equivalence intertwine by their existing fixed
point and special-embedding squares. Forward domain conjugation uses the
inverse element in the inverse-pullback character action. No new series
covariance, lower-action comparison, or source interpretation is assumed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7OriginalLowerSeriesR48
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12
open RegularSemilinearExtensionR8 E6O8DualNormalizerR44 VirtualFiberProduct
open E6O7AlgebraicSeriesPairR45 E6O7OriginalLowerActionR45

variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  {V E X : Type} [Group V] [Group E]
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

include hlower0 in
/-- The SAME chosen lower equivalence intertwines the constructed action. -/
theorem lower_equiv_conjugation (a : B) (m : fixedPoints k FL) :
    eM (lower0 ⟨a.val.val, pair_le_levi x lower0 series a.property⟩ m) =
      conjugationAction M a (eM m) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  change special j rho
      (fixedMap k (Dlevi.inclusion x) FL F hFL
        (lower0 ⟨a.val.val, pair_le_levi x lower0 series a.property⟩ m)) =
    a.val.val * special j rho (fixedMap k (Dlevi.inclusion x) FL F hFL m) * a.val.val⁻¹
  have hpoint (u : MulAction.stabilizer (Extension rho) x) (z : fixedPoints k FL) :
      lower0 u z = lowerAction k G Dlevi x representative himage
        F FL hFL hcomm (action j c rho b hj hc hb) hupper u z :=
    congrArg (fun act : MulAction.stabilizer (Extension rho) x →* MulAut (fixedPoints k FL) =>
      act u z) hlower0
  rw [hpoint]
  change special j rho
      (fixedMap k (Dlevi.inclusion x) FL F hFL
        (lowerMap k G Dlevi x representative himage F FL hFL hcomm
          ⟨a.val.val, pair_le_levi x lower0 series a.property⟩ m)) = _
  rw [lower_equivariant k G Dlevi x representative himage F FL hFL hcomm
    (action j c rho b hj hc hb) hupper]
  exact special_conjugation j c rho b hj hc hb a.val.val
    (fixedMap k (Dlevi.inclusion x) FL F hFL m)

include hlower0 in
/-- The actual actor-level hseries obligation, with no additional premise. -/
theorem original_actor_series [Finite (fixedPoints k F)] (a : B) (theta : Irr M)
    (htheta : pullbackIrr eM theta ∈ series) :
    pullbackIrr eM (Irr.domainConjugate (conjugationAction M a) theta) ∈ series := by
  letI : Finite M := Finite.of_injective
    (fun m : M => fixedMap k (Dlevi.inclusion x) FL F hFL ((eM).symm m))
    ((fixedMap_injective k (Dlevi.inclusion x) FL F hFL).comp (eM).symm.injective)
  obtain ⟨hinv, hseries⟩ := (mem_pair_iff x lower0 series a.val.val⁻¹).mp
    ((pairStabilizer x lower0 series).inv_mem a.property)
  have he : pullbackIrr eM (Irr.domainConjugate (conjugationAction M a) theta) =
      Irr.automorphism (lower0 ⟨a.val.val⁻¹, hinv⟩) (pullbackIrr eM theta) := by
    apply Irr.ext
    intro m
    simp only [pullbackIrr_apply, Irr.automorphism_apply]
    have hi : (⟨a.val.val⁻¹, hinv⟩ : MulAction.stabilizer (Extension rho) x) =
        (⟨a.val.val, pair_le_levi x lower0 series a.property⟩ :
          MulAction.stabilizer (Extension rho) x)⁻¹ := rfl
    rw [hi, map_inv]
    rw [Irr.domainConjugate_apply]
    change theta (conjugationAction M a (eM m)) =
      theta (eM (lower0 ⟨a.val.val, pair_le_levi x lower0 series a.property⟩ m))
    exact congrArg theta (lower_equiv_conjugation k G rho Dlevi x representative himage
      F FL hFL hcomm j c b hj hc hb hupper series lower0 hlower0 ireg iLreg regularPoints hregular
      regularLevi hRegularLevi hAlgebraicIntersection hLP q hq iDual Lstar s qstar hqstar
      dual hfaithful hcentral htransport chi a m).symm
  rw [he]
  exact (hseries _).mp htheta

#check lower_equiv_conjugation
#check original_actor_series

end Feit.E6O7OriginalLowerSeriesR48
