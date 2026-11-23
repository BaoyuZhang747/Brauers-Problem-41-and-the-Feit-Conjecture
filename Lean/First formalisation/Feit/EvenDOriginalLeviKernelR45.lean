import Feit.E6O8OriginalKernelActionR44
import Feit.EvenDOriginalAmbientFibreR44
import Feit.GroupSchemeInnerEndR12

/-! Bind the generic checked kernel-action constructor to the ORIGINAL
D4 semidirect ambient S ⋊ B and its literal lower subgroup M ⋊ B.
The kernel of this lower group over B/Gamma is used without replacing B
by an image. Its action on G is constructed from actual inner conjugation
by the same S-points and the given graph-kernel scheme action. Point
covariance derives the semidirect compatibility; it is not an input.
The same Levi/graph radical squares then give the full kernel radical
restriction. This serves both the toral and A1 quotient-skew routes and
has no special-linear group assumption or new cohomology comparison. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalLeviKernelR45
open AlgebraicSchemeActionR8 GroupSchemeImageNormalizerR8 GroupSchemeInnerEndR12
open E6O8OriginalKernelCoordinatesR44

variable {S B : Type} [Group S] [Group B]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S)=a z m)
  (Gamma : Subgroup B) [Gamma.Normal]
  (k : Type) [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))
  (e : S →* (base k ⟶ G.X)) (graph : Gamma →* Aut G)
  (hpoint : ∀ (g : Gamma) (s : S), e s ≫ (graph g).hom.hom.hom=e (a g.val s))

abbrev innerAction : S →* Aut G := (innerHom k G).comp e

include hpoint in
/-- Derive the actual inner/graph semidirect square by scheme naturality. -/
theorem graph_inner_compatibility (g : Gamma) :
    (innerAction k G e).comp (a g.val).toMonoidHom=
      (MulAut.conj (graph g)).toMonoidHom.comp (innerAction k G e) := by
  apply MonoidHom.ext
  intro s
  have hn := inner_natural k (graph g).hom (e s)
  rw [hpoint] at hn
  have hc : graph g * innerAction k G e s =
      innerAction k G e (a g.val s) * graph g := by
    apply Aut.ext
    exact hn
  change innerAction k G e (a g.val s)=
    graph g * innerAction k G e s * (graph g)⁻¹
  rw [hc,mul_assoc,mul_inv_cancel,mul_one]

local notation "L" => EvenDOriginalAmbientFibreR44.lower a M b hab
local notation "K0" => kernel a Gamma L
local notation "hc" => graph_inner_compatibility a Gamma k G e graph hpoint

/-- The kernel of the literal lower group's original field projection. -/
def action : K0 →* Aut G :=
  E6O8OriginalKernelActionR44.action a Gamma L k G (innerAction k G e) graph hc

/-- The resulting full-kernel action has the actual original finite
conjugation coordinates on every normal point. -/
theorem original_point_covariance (z : K0) (s : S) :
    e s ≫ (action a M b hab Gamma k G e graph hpoint z).hom.hom.hom=
      e (z.val.val.left * a z.val.val.right s * z.val.val.left⁻¹) := by
  let g : Gamma := ⟨z.val.val.right,right_mem a Gamma L z⟩
  have hk := congrArg (fun f : Aut G => f.hom.hom.hom)
    (E6ProperLeviO8KernelActionR43.kernelAction_apply a Gamma
      (coordinates a Gamma L) (right_mem a Gamma L) k G
      (innerAction k G e) graph hc z)
  change (action a M b hab Gamma k G e graph hpoint z).hom.hom.hom=
    (graph g).hom.hom.hom ≫ (innerAction k G e z.val.val.left).hom.hom.hom at hk
  rw [hk,← Category.assoc,hpoint]
  change GroupSchemeFixedPointActionR8.pointEnd k
    (innerEnd k G (e z.val.val.left)) (e (a g.val s))=_
  rw [innerEnd_point,map_mul,map_mul,map_inv]

variable {U : Grp (Over (Spec (CommRingCat.of k)))}
  (i : U ⟶ G) [Mono i]
  (leviRadical : M → Aut U) (graphRadical : Gamma → Aut U)
  (hLevi : ∀ m : M, HomogeneousQuotientTranslationsR8.Normalizes k (i:=i) (e m.val) (leviRadical m).hom)
  (hGraph : ∀ g : Gamma, i ≫ (graph g).hom=(graphRadical g).hom ≫ i)

/-- Full original lower-kernel restriction, obtained from the actual
Levi-point and graph radical squares with the preserved restriction API. -/
def radicalAction : K0 →* Aut U :=
  E6O8OriginalKernelActionR44.radicalAction a Gamma L k G
    (innerAction k G e) graph hc L M le_rfl
    (by intro g hg; exact M.one_mem) (by intro s hs; exact hs)
    i leviRadical graphRadical
    (fun m => (normalizes_iff_square k i (e m.val) (leviRadical m)).mp (hLevi m)) hGraph

theorem original_radical_square (z : K0) :
    i ≫ (action a M b hab Gamma k G e graph hpoint z).hom=
      (radicalAction a M b hab Gamma k G e graph hpoint i
        leviRadical graphRadical hLevi hGraph z).hom ≫ i :=
  E6O8OriginalKernelActionR44.original_radical_square a Gamma L k G
    (innerAction k G e) graph hc L M le_rfl
    (by intro g hg; exact M.one_mem) (by intro s hs; exact hs)
    i leviRadical graphRadical
    (fun m => (normalizes_iff_square k i (e m.val) (leviRadical m)).mp (hLevi m)) hGraph z

end Feit.EvenDOriginalLeviKernelR45
