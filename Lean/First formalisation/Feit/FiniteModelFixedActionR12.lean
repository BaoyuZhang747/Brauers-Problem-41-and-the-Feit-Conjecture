import Feit.CommutingFixedRestrictionR12
import Feit.FiniteModelPointBijectivityR12
import Feit.GroupSchemeLangConjugateR12

/-! Finite-model point bijectivity gives the actual action on an F-fixed
group. A rational Lang conjugator restricts to its ordinary inner action
on that SAME fixed group, conjugating the corrected and standard actions. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.FiniteModelFixedActionR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemePointEndPowerR11 GroupSchemeInnerEndR12
open GroupSchemeImageNormalizerR8 GroupSchemeLangConjugateR12

variable (k : Type) [Field k]
variable (G : Grp (Over (Spec (CommRingCat.of k))))

theorem point_commute (F sigma : End G) (hc : Commute F sigma) :
    Function.Commute (pointEnd k F) (pointEnd k sigma) := by
  intro x
  have hm := congrArg (pointEndHom k) hc.eq
  rw [map_mul, map_mul] at hm
  exact congrArg (fun f : Monoid.End (base k ⟶ G.X) => f x) hm

theorem commute_of_power (sigma F : End G) (m : ℕ) (hp : sigma ^ m = F) :
    Commute F sigma := by
  rw [← hp]
  exact (Commute.refl sigma).pow_left m

def rationalInner (F : End G) (h : base k ⟶ G.X) (hf : pointEnd k F h = h) :
    MulAut (fixedPoints k F) :=
  CommutingFixedRestrictionR12.inner (pointEnd k F) h hf

@[simp] theorem rationalInner_val (F : End G) (h : base k ⟶ G.X)
    (hf : pointEnd k F h = h) (x : fixedPoints k F) :
    (rationalInner k G F h hf x).val = h * x.val * h⁻¹ := rfl

theorem rationalInner_scheme (F : End G) (h : base k ⟶ G.X)
    (hf : pointEnd k F h = h) (x : fixedPoints k F) :
    (rationalInner k G F h hf x).val = pointEnd k (innerEnd k G h) x.val :=
  (innerEnd_point k G h x.val).symm

variable (K : Type) [Field K] [Fintype K] [Algebra K k] [IsAlgClosed k]

def fixedAut (sigma F : End G) (hc : Commute F sigma)
    (hD : FiniteModelSteinbergR11.Domain K k G sigma) : MulAut (fixedPoints k F) :=
  CommutingFixedRestrictionR12.automorphism (pointEnd k F) (pointEnd k sigma)
    (point_commute k G F sigma hc)
    (FiniteModelPointBijectivityR12.point_bijective K k G sigma hD)

@[simp] theorem fixedAut_val (sigma F : End G) (hc : Commute F sigma)
    (hD : FiniteModelSteinbergR11.Domain K k G sigma) (x : fixedPoints k F) :
    (fixedAut k G K sigma F hc hD x).val = pointEnd k sigma x.val := rfl

theorem fixedAut_power (sigma F : End G) (hc : Commute F sigma)
    (hD : FiniteModelSteinbergR11.Domain K k G sigma)
    (m : ℕ) (hp : sigma ^ m = F) : fixedAut k G K sigma F hc hD ^ m = 1 := by
  apply CommutingFixedRestrictionR12.automorphism_power
  intro x
  rw [iterate_apply, hp]
  rfl

theorem corrected_domain (sigma : End G)
    (hD : FiniteModelSteinbergR11.Domain K k G sigma)
    (p h : base k ⟶ G.X) (hh : h⁻¹ * pointEnd k sigma h = p) :
    FiniteModelSteinbergR11.Domain K k G (innerEnd k G p * sigma) := by
  rw [← lang_conjugate k G sigma p h hh]
  exact FiniteModelSteinbergConjugateR11.domain_conjugate K k G sigma hD
    (innerHom k G h).symm

theorem lang_fixed_conjugate (sigma F : End G)
    (hD : FiniteModelSteinbergR11.Domain K k G sigma)
    (p h : base k ⟶ G.X) (hh : h⁻¹ * pointEnd k sigma h = p)
    (hf : pointEnd k F h = h) (m : ℕ)
    (hs : sigma ^ m = F) (ht : (innerEnd k G p * sigma) ^ m = F) :
    (rationalInner k G F h hf)⁻¹ *
        fixedAut k G K sigma F (commute_of_power k G sigma F m hs) hD *
        rationalInner k G F h hf =
      fixedAut k G K (innerEnd k G p * sigma) F
        (commute_of_power k G (innerEnd k G p * sigma) F m ht)
        (corrected_domain k G K sigma hD p h hh) := by
  apply CommutingFixedRestrictionR12.inner_conjugate
  intro x
  have he : sigma * innerEnd k G h =
      innerEnd k G h * (innerEnd k G p * sigma) :=
    lang_intertwines k G sigma p h hh
  have hm := congrArg (pointEndHom k) he
  rw [map_mul, map_mul] at hm
  have hx := congrArg (fun f : Monoid.End (base k ⟶ G.X) => f x) hm
  change pointEnd k sigma (pointEnd k (innerEnd k G h) x) =
    pointEnd k (innerEnd k G h) (pointEnd k (innerEnd k G p * sigma) x) at hx
  simpa only [innerEnd_point] using hx

end Feit.FiniteModelFixedActionR12
