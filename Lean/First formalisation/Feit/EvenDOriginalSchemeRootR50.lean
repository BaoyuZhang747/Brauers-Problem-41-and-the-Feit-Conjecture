import Feit.EvenDOriginalCharacterRootR50
import Feit.FiniteTorusCharacterFourierR3
import Feit.GroupSchemeNormTransportR12
import Feit.GroupSchemeInnerCorrectionR12

/-! The SAME corrected element from the original character-root producer
acts on the represented group scheme. Its already-derived ordered norm
is transported through the actual point-model square, and the retained
R12 scheme identity supplies the scheme power and commutation. The point
action is the literal original corrected actor. The scheme base return
and the actual point-model square remain precise original inputs; equality
of schemes is never inferred from equality on finite or field points.
This internal adapter does not inhabit the original geometric factory,
and the whole even-D promotion remains held. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalSchemeRootR50
open CorrectedAutomorphismNormR6 LangNormCarrier
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12

theorem orderedNorm_eq_twistedProduct {X : Type*} [Group X]
    (f : MulAut X) (b : X) (r : ℕ) :
    orderedNorm f b r = twistedProduct f.toMonoidHom b r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [orderedNorm_succ_right, twistedProduct, ih,
      FiniteTorusCharacterFourierR3.aut_pow_apply]
    rfl

theorem original_corrected_scheme_root
    (k : Type) [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))
    {S X : Type*} [Group S] [Group X]
    (M : Subgroup S) (l : M) (y : S) (e : S →* X)
    (phi : MulAut S) (f : MulAut X) (r : ℕ)
    (hphi : ∀ v : S, e (phi v) = f (e v))
    (hnorm : orderedNorm f (e (l : S) * e y) r = 1)
    (sigma F : End G) (eta : X →* (base k ⟶ G.X))
    (heta : ∀ x : X, eta (f x) = pointEnd k sigma (eta x))
    (hbase : sigma ^ r = F) :
    (innerEnd k G (eta (e (l : S) * e y)) * sigma) ^ r = F ∧
    Commute (innerEnd k G (eta (e (l : S) * e y)) * sigma) F ∧
    ∀ v : S,
      pointEnd k (innerEnd k G (eta (e (l : S) * e y)) * sigma) (eta (e v)) =
        eta (e ((MulAut.conj ((l : S) * y) * phi) v)) := by
  have hpointNorm :
      twistedProduct (pointEnd k sigma) (eta (e (l : S) * e y)) r = 1 := by
    have hh := GroupSchemeNormTransportR12.twistedProduct_map
      f.toMonoidHom (pointEnd k sigma) eta heta (e (l : S) * e y) r
    rw [← orderedNorm_eq_twistedProduct, hnorm, map_one] at hh
    exact hh.symm
  have hreturn :
      (innerEnd k G (eta (e (l : S) * e y)) * sigma) ^ r = F := by
    rw [GroupSchemeInnerCorrectionR12.corrected_power,
      hpointNorm, map_one, one_mul, hbase]
  refine ⟨hreturn, ?_, ?_⟩
  · rw [← hreturn]
    exact Commute.self_pow _ _
  · intro v
    change pointEnd k (innerEnd k G (eta (e (l : S) * e y)))
      (pointEnd k sigma (eta (e v))) = _
    rw [innerEnd_point, ← heta, ← hphi]
    change eta (e (l : S) * e y) * eta (e (phi v)) *
      (eta (e (l : S) * e y))⁻¹ =
        eta (e (((l : S) * y) * phi v * ((l : S) * y)⁻¹))
    simp only [map_mul, map_inv]

set_option pp.maxSteps 20000 in
#check orderedNorm_eq_twistedProduct
set_option pp.maxSteps 20000 in
#check original_corrected_scheme_root
end Feit.EvenDOriginalSchemeRootR50
