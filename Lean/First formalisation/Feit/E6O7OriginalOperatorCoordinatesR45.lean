import Feit.E6O7OriginalLowerCoordinatesR45
import Feit.E6O8OriginalCharacterAttachmentR44

/-! The original signed ordinary induction operator is reindexed through
THE constructed fixed-Levi/literal lower subgroup equivalence and the
actual normal embedding. Its unique selected character then lives on the
exact lower subgroup used by OriginalFromPairWords, with the SAME sign,
values, and operator. No selected-character identity or signed theorem
on the new coordinates is an input. The source signed bijection is the
ordinary chosen-Levi statement; cohomological comparison remains normal
only and separate. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7OriginalOperatorCoordinatesR45
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12
open RegularSemilinearExtensionR8 E6O8DualNormalizerR44 VirtualFiberProduct
open E6O7OriginalLowerCoordinatesR45

variable (k : Type) [Field k]
  {L G Greg Lreg : Grp (Over (Spec (CommRingCat.of k)))}
  (i : L ⟶ G) [Mono i.hom.hom] (ireg : G ⟶ Greg)
  (iLreg : Lreg ⟶ Greg)
  (FL : End L) (F : End G) (hFL : FL ≫ i = i ≫ F)
  {V : Type} [Group V] [Finite V]
  (j : fixedPoints k F →* V) (regularPoints : V →* (base k ⟶ Greg.X))
  (hregular : ∀ n, regularPoints (j n) = pointMap k ireg n.val)
  (regularLevi : Subgroup V)
  (hRegularLevi : ∀ v, v ∈ regularLevi ↔ ∃ x : base k ⟶ Lreg.X,
    regularPoints v = pointMap k iLreg x)
  (hAlgebraicIntersection : ∀ n : base k ⟶ G.X,
    (∃ x : base k ⟶ Lreg.X, pointMap k ireg n = pointMap k iLreg x) ↔
      ∃ x : base k ⟶ L.X, n = pointMap k i x)


variable {E D S Q Qstar : Type} [Group E] [Finite E] [Group D] [Group S] [Group Q] [Group Qstar]
  (rho : E →* MulAut V) (P : Subgroup (V ⋊[rho] E))
  (hLP : ∀ l ∈ regularLevi, (SemidirectProduct.inl l : V ⋊[rho] E) ∈ P)
  (q : normalPair rho P j.range →* Q)
  (hq : q.ker = regularLevi.comap (normalPair rho P j.range).subtype)
  (iDual : D →* S) (Lstar : Subgroup D) (s : S)
  (qstar : D →* Qstar) (hqstar : qstar.ker = Lstar)
  (dual : Q →* Qstar) (hfaithful : Function.Injective dual)
  (hcentral : (Subgroup.centralizer ({s} : Set S)).comap iDual ≤ Lstar)
  (htransport : ∀ n : normalPair rho P j.range, ∃ d : D,
    dual (q n) = qstar d ∧ ∃ l : Lstar,
      iDual d * s * (iDual d)⁻¹ = iDual l.val * s * (iDual l.val)⁻¹)
  (c : V →* MulAut (fixedPoints k F)) (b : E →* MulAut (fixedPoints k F))
  (hj : Function.Injective j)
  (hc : ∀ v n, j (c v n) = v * j n * v⁻¹)
  (hb : ∀ e n, j (b e n) = rho e (j n))
  (chi : Irr (fixedPoints k F))

local notation "A" => E6O8OriginalFullActorR44.actor j c rho b hj hc hb chi
local notation "N" => E6O8OriginalFullActorR44.normal j c rho b hj hc hb chi
local notation "B" => P.subgroupOf A
local notation "f" => fixedMap k i FL F hFL

local notation "eM" => lowerEquiv k i ireg iLreg FL F hFL j regularPoints hregular regularLevi hRegularLevi hAlgebraicIntersection rho P hLP q hq iDual Lstar s qstar hqstar dual hfaithful hcentral htransport c b hj hc hb chi
local notation "eN" => E6O8OriginalFullActorR44.normalEquiv j c rho b hj hc hb chi
local notation "chiN" => E6O8OriginalCharacterAttachmentR44.normalCharacter j c rho b hj hc hb chi

local notation "finiteChosen" =>
  Finite.of_injective (fun m => j (fixedMap k i FL F hFL m))
    (hj.comp (fixedMap_injective k i FL F hFL))
variable (R : (fixedPoints k FL → cyclotomicClosure) →ₗ[cyclotomicClosure]
  (fixedPoints k F → cyclotomicClosure))

/-- Exact ordinary operator in the original actor coordinates. -/
def originalOperator : ((N).subgroupOf B → cyclotomicClosure) →ₗ[cyclotomicClosure]
    (N → cyclotomicClosure) where
  toFun u n := R (fun m => u (eM m)) ((eN).symm n)
  map_add' u v := by
    funext n
    exact congrFun (R.map_add (fun m => u (eM m)) (fun m => v (eM m))) ((eN).symm n)
  map_smul' a u := by
    funext n
    exact congrFun (R.map_smul a (fun m => u (eM m))) ((eN).symm n)

local notation "Rorig" => originalOperator k i ireg iLreg FL F hFL j regularPoints hregular regularLevi hRegularLevi hAlgebraicIntersection rho P hLP q hq iDual Lstar s qstar hqstar dual hfaithful hcentral htransport c b hj hc hb chi R

private theorem pullback_coefficient (beta : Irr ((N).subgroupOf B)) (m : fixedPoints k FL) :
    letI : Finite (fixedPoints k FL) := finiteChosen
    (pullbackIrr eM beta).closureValue m = beta.closureValue (eM m) := by
  letI : Finite (fixedPoints k FL) := finiteChosen
  apply Subtype.ext
  simp only [Irr.closureValue_coe, pullbackIrr_apply]

/-- The unique signed chosen-Levi preimage supplies the literal lower
character required by the retained final original-conclusion theorem. -/
theorem original_signed_unique
    (series : Set (Irr (fixedPoints k FL))) (rankSign : ℕ) :
    letI : Finite (fixedPoints k FL) := finiteChosen
    ∀ (hSigned : ∃! theta : Irr (fixedPoints k FL), theta ∈ series ∧
      ∀ n, chi n = ((-1 : cyclotomicClosure)^rankSign * R theta.closureValue n : ℂ)),
    ∃! beta : Irr ((N).subgroupOf B), pullbackIrr eM beta ∈ series ∧
      ∀ n, chiN n = ((-1 : cyclotomicClosure)^rankSign * Rorig beta.closureValue n : ℂ) := by
  letI : Finite (fixedPoints k FL) := finiteChosen
  intro hSigned
  obtain ⟨theta, htheta, hu⟩ := hSigned
  let beta := lowerCharacter k i ireg iLreg FL F hFL j regularPoints hregular regularLevi hRegularLevi hAlgebraicIntersection rho P hLP q hq iDual Lstar s qstar hqstar dual hfaithful hcentral htransport c b hj hc hb chi theta
  have hback : pullbackIrr eM beta = theta := by
    apply Irr.ext
    intro m
    exact (pullbackIrr_apply eM beta m).trans
      (lowerCharacter_value k i ireg iLreg FL F hFL j regularPoints hregular regularLevi hRegularLevi hAlgebraicIntersection rho P hLP q hq iDual Lstar s qstar hqstar dual hfaithful hcentral htransport c b hj hc hb chi theta m)
  have hcoeff : (fun m => beta.closureValue (eM m)) = theta.closureValue := by
    funext m
    rw [← pullback_coefficient, hback]
  have hmem : pullbackIrr eM beta ∈ series := by
    rw [hback]
    exact htheta.1
  refine ⟨beta, ⟨hmem, ?_⟩, ?_⟩
  · intro n
    change chiN n = ((-1 : cyclotomicClosure)^rankSign *
      R (fun m => beta.closureValue (eM m)) ((eN).symm n) : ℂ)
    rw [hcoeff, E6O8OriginalCharacterAttachmentR44.normalCharacter_apply]
    exact htheta.2 ((eN).symm n)
  · intro beta' hbeta'
    have hsource : ∀ n, chi n = ((-1 : cyclotomicClosure)^rankSign *
        R (pullbackIrr eM beta').closureValue n : ℂ) := by
      intro n
      have hn := hbeta'.2 (eN n)
      have hc : (fun m => beta'.closureValue (eM m)) =
          (pullbackIrr eM beta').closureValue := by
        funext m
        exact (pullback_coefficient k i ireg iLreg FL F hFL j regularPoints hregular regularLevi hRegularLevi hAlgebraicIntersection rho P hLP q hq iDual Lstar s qstar hqstar dual hfaithful hcentral htransport c b hj hc hb chi beta' m).symm
      change chiN (eN n) = ((-1 : cyclotomicClosure)^rankSign *
        R (fun m => beta'.closureValue (eM m)) ((eN).symm (eN n)) : ℂ) at hn
      simpa only [E6O8OriginalCharacterAttachmentR44.normalCharacter_apply,
        MulEquiv.symm_apply_apply, hc] using hn
    have he : pullbackIrr eM beta' = pullbackIrr eM beta :=
      (hu _ ⟨hbeta'.1, hsource⟩).trans hback.symm
    apply Irr.ext
    intro n
    have hv := congrArg (fun xi : Irr (fixedPoints k FL) => xi ((eM).symm n)) he
    simpa only [pullbackIrr_apply, MulEquiv.apply_symm_apply] using hv

end Feit.E6O7OriginalOperatorCoordinatesR45
