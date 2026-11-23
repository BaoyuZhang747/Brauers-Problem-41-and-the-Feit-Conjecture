import Feit.FiniteModelFixedPowerR12

/-! Conjugate the original subgroup inclusion by the SAME rational Lang
witness. The resulting fixed-group embedding is literal S-conjugation;
the standard action and all its powers preserve its actual image. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeConjugatedFixedInclusionR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 GroupSchemeInnerEndR12
open GroupSchemeImageNormalizerR8 GroupSchemeLangConjugateR12 GroupSchemeNormTransportR12
open FiniteModelFixedActionR12 FiniteModelFixedInclusionR12 FiniteModelFixedPowerR12

variable (k : Type) [Field k]
variable {H G : Grp (Over (Spec (CommRingCat.of k)))}

def conjugatedInclusion (i : H ⟶ G) (h : base k ⟶ G.X) : H ⟶ G :=
  i ≫ (innerHom k G h).hom

theorem conjugatedInclusion_fixed (i : H ⟶ G) (FH : End H) (F : End G)
    (hF : FH ≫ i = i ≫ F) (h : base k ⟶ G.X) (hf : pointEnd k F h = h) :
    FH ≫ conjugatedInclusion k i h = conjugatedInclusion k i h ≫ F := by
  have hc : (innerHom k G h).hom ≫ F = F ≫ (innerHom k G h).hom := by
    have he := innerEnd_natural k G F h
    rw [hf] at he
    exact he
  unfold conjugatedInclusion
  rw [← Category.assoc, hF, Category.assoc, ← hc, ← Category.assoc]

theorem conjugatedInclusion_intertwines (i : H ⟶ G) (tauH : End H) (sigma : End G)
    (p h : base k ⟶ G.X) (hh : h⁻¹ * pointEnd k sigma h = p)
    (hi : tauH ≫ i = i ≫ (innerEnd k G p * sigma)) :
    tauH ≫ conjugatedInclusion k i h = conjugatedInclusion k i h ≫ sigma := by
  unfold conjugatedInclusion
  rw [← Category.assoc, hi, Category.assoc,
    ← lang_intertwines k G sigma p h hh, ← Category.assoc]

def conjugatedFixedMap (i : H ⟶ G) (FH : End H) (F : End G)
    (hF : FH ≫ i = i ≫ F) (h : base k ⟶ G.X) (hf : pointEnd k F h = h) :
    fixedPoints k FH →* fixedPoints k F :=
  fixedMap k (conjugatedInclusion k i h) FH F
    (conjugatedInclusion_fixed k i FH F hF h hf)

@[simp] theorem conjugatedFixedMap_val (i : H ⟶ G) (FH : End H) (F : End G)
    (hF : FH ≫ i = i ≫ F) (h : base k ⟶ G.X) (hf : pointEnd k F h = h)
    (x : fixedPoints k FH) :
    (conjugatedFixedMap k i FH F hF h hf x).val = h * pointMap k i x.val * h⁻¹ := by
  change x.val ≫ (i.hom.hom ≫ (innerHom k G h).hom.hom.hom) = _
  rw [← Category.assoc]
  exact innerEnd_point k G h (pointMap k i x.val)

theorem conjugatedFixedMap_eq (i : H ⟶ G) (FH : End H) (F : End G)
    (hF : FH ≫ i = i ≫ F) (h : base k ⟶ G.X) (hf : pointEnd k F h = h) :
    conjugatedFixedMap k i FH F hF h hf =
      (rationalInner k G F h hf).toMonoidHom.comp (fixedMap k i FH F hF) := by
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  exact conjugatedFixedMap_val k i FH F hF h hf x

theorem conjugatedFixedMap_injective (i : H ⟶ G) [Mono i.hom.hom]
    (FH : End H) (F : End G) (hF : FH ≫ i = i ≫ F)
    (h : base k ⟶ G.X) (hf : pointEnd k F h = h) :
    Function.Injective (conjugatedFixedMap k i FH F hF h hf) := by
  rw [conjugatedFixedMap_eq]
  exact (rationalInner k G F h hf).injective.comp (fixedMap_injective k i FH F hF)

section Action
variable (K : Type) [Field K] [Fintype K] [Algebra K k] [IsAlgClosed k]
variable (i : H ⟶ G) (FH : End H) (F : End G) (hF : FH ≫ i = i ≫ F)
variable (tauH : End H) (sigma : End G) (p h : base k ⟶ G.X)
variable (hh : h⁻¹ * pointEnd k sigma h = p) (hf : pointEnd k F h = h)
variable (hi : tauH ≫ i = i ≫ (innerEnd k G p * sigma))
variable (hcH : Commute FH tauH) (hcG : Commute F sigma)
variable (hDH : FiniteModelSteinbergR11.Domain K k H tauH)
variable (hDG : FiniteModelSteinbergR11.Domain K k G sigma)

include hh hi in
theorem conjugatedFixedMap_pow_equivariant (d : ℕ) (x : fixedPoints k FH) :
    conjugatedFixedMap k i FH F hF h hf ((fixedAut k H K tauH FH hcH hDH ^ d) x) =
      (fixedAut k G K sigma F hcG hDG ^ d) (conjugatedFixedMap k i FH F hF h hf x) := by
  exact fixedMap_pow_equivariant K k G H (conjugatedInclusion k i h) FH F
    (conjugatedInclusion_fixed k i FH F hF h hf) tauH sigma
    (conjugatedInclusion_intertwines k i tauH sigma p h hh hi) hcH hcG hDH hDG d x

include hh hi hcH hDH in
theorem conjugatedFixedMap_range_stable (d : ℕ) :
    (conjugatedFixedMap k i FH F hF h hf).range.map
        (fixedAut k G K sigma F hcG hDG ^ d).toMonoidHom =
      (conjugatedFixedMap k i FH F hF h hf).range := by
  have he : (fixedAut k G K sigma F hcG hDG ^ d).toMonoidHom.comp
        (conjugatedFixedMap k i FH F hF h hf) =
      (conjugatedFixedMap k i FH F hF h hf).comp
        (fixedAut k H K tauH FH hcH hDH ^ d).toMonoidHom := by
    apply MonoidHom.ext
    intro x
    exact (conjugatedFixedMap_pow_equivariant k K i FH F hF tauH sigma p h hh hf hi
      hcH hcG hDH hDG d x).symm
  have hr : (fixedAut k H K tauH FH hcH hDH ^ d).toMonoidHom.range = ⊤ :=
    MonoidHom.range_eq_top_of_surjective _ (fixedAut k H K tauH FH hcH hDH ^ d).surjective
  rw [MonoidHom.map_range, he, MonoidHom.range_comp, hr, ← MonoidHom.range_eq_map]
end Action

end Feit.GroupSchemeConjugatedFixedInclusionR12
