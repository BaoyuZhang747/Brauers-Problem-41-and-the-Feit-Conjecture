import Feit.HomogeneousSkewFixedPointsR8
import Feit.CategoricalSkewRotationR8
import Feit.SourceLeviSkewPointNaturalityR10

/-! Original T3 coordinates, with manuscript f = r+1. The last-to-first
map is Fp followed by tau, so the retained skew parameter is tau.symm.
Only positive Frobenius powers occur. The finite phi is identified by its
literal point formula; no scheme Frobenius is inverted. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalRotatedPointsR51
local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 GroupSchemeProductNormalizerR8
open HomogeneousQuotientProductNaturalityR8 HomogeneousQuotientSkewWordR8
open HomogeneousSkewLangTranslationR8 HomogeneousSkewFixedPointsR8
open CyclicEndomorphismFixedR8 SkewEndomorphismNaturalityR8
variable (k : Type) [Field k] (r : ℕ)
  (G : Grp (Over (Spec (CommRingCat.of k)))) (tau : Aut G) (Fp : End G)

def originalF : End G := (Fp ^ (r+1) : End G) ≫ tau.hom

def originalPhi : End (product G (r+1)) :=
  groupMap k (Fin (r+1)) (fun _ => G) (fun _ => G)
    (predecessor r) (ambientStep k r G tau.symm Fp)

def originalEta : Aut (product G (r+1)) :=
  CategoricalSkewRotationR8.rotation G tau.symm r

theorem original_power : (Fp ^ (r+1) : End G) =
    originalF k r G tau Fp ≫ tau.symm.hom := by
  simp only [originalF, Iso.symm_hom, Category.assoc,
    tau.hom_inv_id, Category.comp_id]

theorem original_phi_zero :
    originalPhi k r G tau Fp ≫ Pi.π (fun _ : Fin (r+1) => G) 0 =
      Pi.π (fun _ : Fin (r+1) => G) (Fin.last r) ≫ Fp ≫ tau.hom := by
  rw [originalPhi, groupMap_eq_skew]
  exact SkewGroupSchemeFixedR8.skew_zero G tau.symm Fp r

theorem original_phi_factor :
    originalPhi k r G tau Fp =
      productMap Fp (r+1) ≫ (originalEta k r G tau).inv := by
  rw [originalPhi, groupMap_eq_skew]
  exact CategoricalSkewRotationR8.skew_factor G tau.symm r Fp

def originalEmbedding : fixedPoints k (originalF k r G tau Fp) →*
    (base k ⟶ (product G (r+1)).X) :=
  (pointTuple k r G Fp).comp (inclusion k (originalF k r G tau Fp))

theorem original_embedding_fixed (x : fixedPoints k (originalF k r G tau Fp)) :
    originalEmbedding k r G tau Fp x ≫ (originalPhi k r G tau Fp).hom.hom =
      originalEmbedding k r G tau Fp x :=
  pointTuple_fixed k r G Fp tau.symm (originalF k r G tau Fp)
    (original_power k r G tau Fp) x.val x.property

theorem original_embedding_injective :
    Function.Injective (originalEmbedding k r G tau Fp) := by
  intro x y h
  apply Subtype.ext
  have hh := congrArg (pointProjection k (Fin (r+1)) (fun _ => G) 0) h
  exact (pointTuple_zero k r G Fp x.val).symm.trans
    (hh.trans (pointTuple_zero k r G Fp y.val))

theorem original_embedding_is_fixedIso :
    originalEmbedding k r G tau Fp =
      (inclusion k (originalPhi k r G tau Fp)).comp
        (fixedIso k r G tau.symm Fp (originalF k r G tau Fp)
          (original_power k r G tau Fp)).toMonoidHom := rfl

theorem original_eta_point
    (phi : MulAut (fixedPoints k (originalF k r G tau Fp)))
    (hphi : ∀ x, (phi x).val = x.val ≫ Fp.hom.hom)
    (x : fixedPoints k (originalF k r G tau Fp)) :
    originalEmbedding k r G tau Fp x ≫ (originalEta k r G tau).hom.hom.hom =
      originalEmbedding k r G tau Fp (phi x) := by
  have h := congrArg (fun z => z ≫ (originalEta k r G tau).hom.hom.hom)
    (original_embedding_fixed k r G tau Fp x)
  rw [original_phi_factor] at h
  have hc : (originalEta k r G tau).inv.hom.hom ≫
      (originalEta k r G tau).hom.hom.hom = 𝟙 (product G (r+1)).X :=
    congrArg (fun a : End (product G (r+1)) => a.hom.hom)
      (originalEta k r G tau).inv_hom_id
  change ((originalEmbedding k r G tau Fp x ≫ (productMap Fp (r+1)).hom.hom) ≫
      (originalEta k r G tau).inv.hom.hom) ≫ (originalEta k r G tau).hom.hom.hom = _ at h
  simp only [Category.assoc, hc, Category.comp_id] at h
  calc
    _ = originalEmbedding k r G tau Fp x ≫ (productMap Fp (r+1)).hom.hom := h.symm
    _ = pointTuple k r G Fp (x.val ≫ Fp.hom.hom) :=
      SourceLeviSkewPointNaturalityR10.pointTuple_natural k G G Fp Fp Fp rfl r x.val
    _ = originalEmbedding k r G tau Fp (phi x) := by
      change pointTuple k r G Fp (x.val ≫ Fp.hom.hom) = pointTuple k r G Fp (phi x).val
      rw [hphi]

theorem original_eta_commutes (hcomm : tau.hom ≫ Fp = Fp ≫ tau.hom) :
    (originalEta k r G tau).hom ≫ originalPhi k r G tau Fp =
      originalPhi k r G tau Fp ≫ (originalEta k r G tau).hom := by
  rw [originalPhi, groupMap_eq_skew]
  exact CategoricalSkewRotationR8.commutes_skew G tau.symm r Fp
    (inverse_square Fp tau tau hcomm.symm).symm

end Feit.TrialityOriginalRotatedPointsR51
