import Feit.E6O8OriginalIntersectionR44
import Feit.FiniteModelFixedInclusionR12

/-! The SAME selected algebraic Levi supplies the literal lower group of
O8. The distinct regular Levi in Greg retains diagonal elements. Its
rational-point dictionary and the algebraic intersection with G derive
the fixed-image equality using the original Frobenius square and monicity; no equality of
finite lower subgroups is assumed. The retained dual-normalizer argument
then identifies the original normal/pair intersection with the image of
this exact fixedMap. The regular Levi may contain diagonal elements
outside the normal group. This is an original source specialization,
not a claim that finite-point equality determines a scheme morphism. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7OriginalLeviIntersectionR45
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12
open RegularSemilinearExtensionR8 E6O8DualNormalizerR44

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

include hregular hRegularLevi hAlgebraicIntersection in
theorem fixed_image_iff (n : fixedPoints k F) :
    j n ∈ regularLevi ↔ n ∈ (fixedMap k i FL F hFL).range := by
  constructor
  · intro hn
    have hreg : ∃ y : base k ⟶ Lreg.X,
        pointMap k ireg n.val = pointMap k iLreg y := by
      simpa only [hregular] using (hRegularLevi (j n)).mp hn
    obtain ⟨x, hx⟩ := (hAlgebraicIntersection n.val).mp hreg
    have hi : pointMap k i x = n.val := hx.symm
    have hfix : pointEnd k FL x = x := by
      apply (cancel_mono i.hom.hom).mp
      change pointMap k i (pointEnd k FL x) = pointMap k i x
      rw [point_intertwines k i FL F hFL, hi]
      exact n.property
    exact ⟨⟨x, hfix⟩, Subtype.ext hi⟩
  · rintro ⟨x, rfl⟩
    apply (hRegularLevi _).mpr
    rw [hregular]
    exact (hAlgebraicIntersection (fixedMap k i FL F hFL x).val).mpr ⟨x.val, rfl⟩

include hregular hRegularLevi hAlgebraicIntersection in
theorem original_intersection
    {E D S Q Qstar : Type} [Group E] [Group D] [Group S] [Group Q] [Group Qstar]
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
        iDual d * s * (iDual d)⁻¹ = iDual l.val * s * (iDual l.val)⁻¹) :
    (special j rho).range ⊓ P =
      ((special j rho).comp (fixedMap k i FL F hFL)).range := by
  rw [E6O8OriginalIntersectionR44.original_intersection j rho P regularLevi
    hLP q hq iDual Lstar s qstar hqstar dual hfaithful hcentral htransport]
  ext a
  constructor
  · rintro ⟨v, ⟨⟨n, hn⟩, hl⟩, ha⟩
    have hnL : j n ∈ regularLevi := by
      rw [hn]
      exact hl
    obtain ⟨x, hx⟩ := (fixed_image_iff k i ireg iLreg FL F hFL j regularPoints
      hregular regularLevi hRegularLevi hAlgebraicIntersection n).mp hnL
    refine ⟨x, ?_⟩
    change SemidirectProduct.inl (j (fixedMap k i FL F hFL x)) = a
    rw [hx, hn]
    exact ha
  · rintro ⟨x, rfl⟩
    refine ⟨j (fixedMap k i FL F hFL x), ⟨⟨fixedMap k i FL F hFL x, rfl⟩, ?_⟩, rfl⟩
    exact (fixed_image_iff k i ireg iLreg FL F hFL j regularPoints hregular regularLevi
      hRegularLevi hAlgebraicIntersection (fixedMap k i FL F hFL x)).mpr ⟨x, rfl⟩

end Feit.E6O7OriginalLeviIntersectionR45
