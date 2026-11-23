import Feit.TrialityOriginalDualCycleR51
import Feit.TrialityOriginalProductCentralizerR51

/-! Full geometric-point centralizers for the original opposite dual cycle.
The only Frobenius input is bijectivity on geometric points. Each coordinate
uses the same positive scheme morphism as the fixed-point equivalence. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalDualCentralizerR51
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 GroupSchemeProductNormalizerR8
open CyclicEndomorphismFixedR8 (product)
open TrialityOriginalDualCycleR51
variable (k : Type) [Field k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable (r : ℕ) (G : Grp (Over (Spec (CommRingCat.of k))))
  (tau : Aut G) (Fp : End G)

theorem dual_alpha_bijective (hFp : Function.Bijective (pointEnd k Fp))
    (j : Fin (r+1)) : Function.Bijective (pointEnd k (dualAlpha k r G tau Fp j)) := by
  have he : (pointEnd k (dualAlpha k r G tau Fp j) :
      (base k ⟶ G.X) → (base k ⟶ G.X)) =
      (pointAut k tau) ∘ (pointEnd k Fp)^[r+1-j.val] := by
    funext x
    rw [Function.comp_apply, F4ProductFixedPointsR35.point_iteration k Fp]
    change x ≫ ((Fp^(r+1-j.val) : End G).hom.hom ≫ tau.hom.hom.hom) =
      (x ≫ (Fp^(r+1-j.val) : End G).hom.hom) ≫ tau.hom.hom.hom
    exact (Category.assoc x (Fp^(r+1-j.val) : End G).hom.hom tau.hom.hom.hom).symm
  rw [he]
  exact (pointAut k tau).bijective.comp (hFp.iterate (r+1-j.val))

def coordinates : (base k ⟶ (product G (r+1)).X) →* (Fin (r+1) → (base k ⟶ G.X)) where
  toFun x j := pointProjection k (Fin (r+1)) (fun _ => G) j x
  map_one' := by funext j; exact (pointProjection k (Fin (r+1)) (fun _ => G) j).map_one
  map_mul' x y := by funext j; exact (pointProjection k (Fin (r+1)) (fun _ => G) j).map_mul x y

theorem coordinates_injective : Function.Injective (coordinates k r G) := by
  intro x y h
  apply underlying_hom_ext k (Fin (r+1)) (fun _ => G)
  intro j
  exact congrFun h j

theorem coordinates_dual_tuple (s : base k ⟶ G.X) :
    coordinates k r G (dualTuple k r G tau Fp s) =
      fun j => pointEnd k (dualAlpha k r G tau Fp j) s := by
  funext j
  exact dual_tuple_projection k r G tau Fp s j

/-- Actual product of the images of the original full Levi point group under
the SAME coordinate isogenies. No connected centralizer replacement occurs. -/
def dualLeviPoints (L : Subgroup (base k ⟶ G.X)) :
    Subgroup (base k ⟶ (product G (r+1)).X) :=
  (Subgroup.pi Set.univ (fun j => L.map (pointEnd k (dualAlpha k r G tau Fp j)))).comap
    (coordinates k r G)

theorem original_product_centralizer
    (hFp : Function.Bijective (pointEnd k Fp)) (s : base k ⟶ G.X) :
    Subgroup.centralizer ({dualTuple k r G tau Fp s} :
      Set (base k ⟶ (product G (r+1)).X)) =
      dualLeviPoints k r G tau Fp (Subgroup.centralizer ({s} : Set (base k ⟶ G.X))) := by
  ext z
  change z ∈ Subgroup.centralizer ({dualTuple k r G tau Fp s} : Set _) ↔
    coordinates k r G z ∈ Subgroup.pi Set.univ (fun j =>
      (Subgroup.centralizer ({s} : Set _)).map (pointEnd k (dualAlpha k r G tau Fp j)))
  rw [← TrialityOriginalProductCentralizerR51.original_tuple_centralizer
    (fun j => pointEnd k (dualAlpha k r G tau Fp j))
    (dual_alpha_bijective k r G tau Fp hFp) s]
  rw [← coordinates_dual_tuple k r G tau Fp s]
  simp only [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    simpa only [map_mul] using congrArg (coordinates k r G) h
  · intro h
    apply coordinates_injective k r G
    simpa only [map_mul] using h

theorem original_full_centralizer_le
    (hFp : Function.Bijective (pointEnd k Fp)) (s : base k ⟶ G.X)
    (L : Subgroup (base k ⟶ G.X))
    (hC : Subgroup.centralizer ({s} : Set (base k ⟶ G.X)) ≤ L) :
    Subgroup.centralizer ({dualTuple k r G tau Fp s} :
      Set (base k ⟶ (product G (r+1)).X)) ≤ dualLeviPoints k r G tau Fp L := by
  rw [original_product_centralizer k r G tau Fp hFp s]
  intro z hz
  change coordinates k r G z ∈ Subgroup.pi Set.univ
    (fun j => L.map (pointEnd k (dualAlpha k r G tau Fp j)))
  apply (Subgroup.mem_pi Set.univ).mpr
  intro j hj
  exact Subgroup.map_mono hC ((Subgroup.mem_pi Set.univ).mp hz j hj)

/-- The SAME original F-fixed parameter, via the proved first-coordinate
equivalence, has its entire geometric centralizer in the original dual Levi. -/
theorem original_fixed_parameter_centralizer
    (hcomm : tau.hom ≫ Fp = Fp ≫ tau.hom)
    (hFp : Function.Bijective (pointEnd k Fp))
    (s : fixedPoints k (TrialityOriginalRotatedPointsR51.originalF k r G tau Fp))
    (L : Subgroup (base k ⟶ G.X))
    (hC : Subgroup.centralizer ({s.val} : Set (base k ⟶ G.X)) ≤ L) :
    Subgroup.centralizer ({(fixedEquiv k r G tau Fp hcomm s).val} :
      Set (base k ⟶ (product G (r+1)).X)) ≤ dualLeviPoints k r G tau Fp L :=
  original_full_centralizer_le k r G tau Fp hFp s.val L hC

end Feit.TrialityOriginalDualCentralizerR51
