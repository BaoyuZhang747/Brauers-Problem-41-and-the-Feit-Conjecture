import Feit.E6O7OriginalLeviIntersectionR45
import Feit.E6O8OriginalFullActorR44
import Feit.VirtualCentralizerTheorem

/-! Attach the SAME selected Levi fixed group to the literal lower
subgroup of the ORIGINAL chi-stabilizer actor. Its range equality is
obtained from the checked algebraic-intersection/dual-normalizer producer,
not supplied as a finite-subgroup conclusion. The normal map is the actual
special embedding, with no quotient of N or loss of diagonal coordinates.
The selected lower character is transported with exact values and field.
This provides the coordinates consumed by the retained ordinary-operator
and normal-only cohomology comparison; those source inputs stay separate. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7OriginalLowerCoordinatesR45
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12
open RegularSemilinearExtensionR8 E6O8DualNormalizerR44 VirtualFiberProduct

variable (k : Type) [Field k]
  {L G Greg Lreg : Grp (Over (Spec (CommRingCat.of k)))}
  (i : L ⟶ G) [Mono i.hom.hom] (ireg : G ⟶ Greg)
  (iLreg : Lreg ⟶ Greg)
  (FL : End L) (F : End G) (hFL : FL ≫ i = i ≫ F)
  {V : Type} [Group V]
  (j : fixedPoints k F →* V) (regularPoints : V →* (base k ⟶ Greg.X))
  (hregular : ∀ n, regularPoints (j n) = pointMap k ireg n.val)
  (regularLevi : Subgroup V)
  (hRegularLevi : ∀ v, v ∈ regularLevi ↔ ∃ x : base k ⟶ Lreg.X,
    regularPoints v = pointMap k iLreg x)
  (hAlgebraicIntersection : ∀ n : base k ⟶ G.X,
    (∃ x : base k ⟶ Lreg.X, pointMap k ireg n = pointMap k iLreg x) ↔
      ∃ x : base k ⟶ L.X, n = pointMap k i x)


variable {E D S Q Qstar : Type} [Group E] [Group D] [Group S] [Group Q] [Group Qstar]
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
local notation "hIntersection" => E6O7OriginalLeviIntersectionR45.original_intersection
  k i ireg iLreg FL F hFL j regularPoints hregular regularLevi hRegularLevi
  hAlgebraicIntersection rho P hLP q hq iDual Lstar s qstar hqstar dual hfaithful hcentral htransport

/-- The chosen fixed-point Levi maps into the literal normal/pair subgroup. -/
def lowerEmbedding : fixedPoints k FL →* (N).subgroupOf B where
  toFun m := ⟨⟨E6O8OriginalFullActorR44.normalEmbedding j c rho b hj hc hb chi (f m), by
    have hm : special j rho (f m) ∈ (special j rho).range ⊓ P := by
      rw [hIntersection]
      exact ⟨m, rfl⟩
    exact hm.2⟩, ⟨f m, rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change special j rho (f 1) = 1
    rw [map_one, map_one]
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change special j rho (f (x*y)) = special j rho (f x) * special j rho (f y)
    rw [map_mul, map_mul]

local notation "embed" => lowerEmbedding k i ireg iLreg FL F hFL j regularPoints hregular regularLevi hRegularLevi hAlgebraicIntersection rho P hLP q hq iDual Lstar s qstar hqstar dual hfaithful hcentral htransport c b hj hc hb chi

/-- No choice of a second lower subgroup or character is made. -/
def lowerEquiv : fixedPoints k FL ≃* (N).subgroupOf B :=
  MulEquiv.ofBijective embed ⟨by
    intro x y hxy
    apply fixedMap_injective k i FL F hFL
    apply special_injective j rho hj
    exact congrArg (fun z : (N).subgroupOf B => z.val.val.val) hxy,
  by
    intro z
    have hzN : z.val.val.val ∈ (special j rho).range := by
      obtain ⟨n, hn⟩ := z.property
      exact ⟨n, congrArg Subtype.val hn⟩
    have hz : z.val.val.val ∈ (special j rho).range ⊓ P := ⟨hzN, z.val.property⟩
    rw [hIntersection] at hz
    obtain ⟨m, hm⟩ := hz
    refine ⟨m, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact hm⟩

local notation "eM" => lowerEquiv k i ireg iLreg FL F hFL j regularPoints hregular regularLevi hRegularLevi hAlgebraicIntersection rho P hLP q hq iDual Lstar s qstar hqstar dual hfaithful hcentral htransport c b hj hc hb chi

theorem lowerEquiv_value (m : fixedPoints k FL) :
    (eM m).val.val.val = special j rho (fixedMap k i FL F hFL m) := rfl

def lowerCharacter (theta : Irr (fixedPoints k FL)) : Irr ((N).subgroupOf B) :=
  pullbackIrr (eM).symm theta

theorem lowerCharacter_value (theta : Irr (fixedPoints k FL)) (m : fixedPoints k FL) :
    lowerCharacter k i ireg iLreg FL F hFL j regularPoints hregular regularLevi hRegularLevi hAlgebraicIntersection rho P hLP q hq iDual Lstar s qstar hqstar dual hfaithful hcentral htransport c b hj hc hb chi theta (eM m) = theta m := by
  simp only [lowerCharacter, pullbackIrr_apply, MulEquiv.symm_apply_apply]

theorem lowerCharacter_field (theta : Irr (fixedPoints k FL)) :
    (lowerCharacter k i ireg iLreg FL F hFL j regularPoints hregular regularLevi hRegularLevi hAlgebraicIntersection rho P hLP q hq iDual Lstar s qstar hqstar dual hfaithful hcentral htransport c b hj hc hb chi theta).field = theta.field :=
  VirtualCentralizer.pullbackIrr_field _ _

end Feit.E6O7OriginalLowerCoordinatesR45
