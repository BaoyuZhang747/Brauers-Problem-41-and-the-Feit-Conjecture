import Feit.TrialityTrivialKernelFullBasisR56
import Feit.CoinducedAutomorphismSupportR24

/-! For the literal trivial source, actual field-fixed representatives of ALL
double cosets directly imply commutation with the full coinduced endomorphism
space. This uses support evaluation and the proved full actual-cell basis;
no Hecke parameters, normalized word presentation or centrality premise.
The source intertwiner T is the SAME arbitrary invertible map, allowing the
actual extension Xi used downstream; its being the identity is not assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityTrivialKernelFixedCellsR56
open Representation CoinductionSupport CoinducedSupportEvaluationR16
open TrialityTrivialKernelCoordinatesR56 TrialityTrivialKernelSupportLineR56
open TrialityTrivialKernelFullBasisR56 CoinducedDoubleCosetDecompositionR16
open CoinducedAutomorphismSupportR24

variable {G : Type*} [Group G] [Fintype G] (P : Subgroup G) [P.FiniteIndex]
local notation "V" => Fin 1 → ℂ
local notation "X" => Representation.trivial ℂ P V
local notation "R" => coind P.subtype X
local notation "CP" => coindV P.subtype X
local notation "End" => IntertwiningMap R R

/-- The delta operator depends only on its actual subgroup double coset. -/
theorem delta_eq_of_cell (x y : G) (h : cellOf P x = cellOf P y) :
    deltaOperator P x = deltaOperator P y := by
  classical
  unfold deltaOperator
  congr 1
  apply Subtype.ext
  funext z
  change (if cellOf P z = cellOf P x then (1 : ℂ) else 0) =
    (if cellOf P z = cellOf P y then (1 : ℂ) else 0)
  rw [h]

variable (a : MulAut G) (hP : P.map a.toMonoidHom = P) (T : V ≃ₗ[ℂ] V)
private theorem trivial_covariance (p : P) (v : V) : T (X p v) =
    X (CoinducedAutomorphismTransportR13.subgroupEquiv a P P hP p) (T v) := rfl
local notation "hT" => trivial_covariance P a hP T
local notation "E" => Representation.Equiv.toLinearEquiv
  (CoinducedCoefficientTransportR13.equiv a P P hP X X T hT)

/-- Conjugation fixes the actual cell operator when its representative is fixed. -/
theorem delta_conjugate (n : G) (hn : a n = n) :
    conjugate a P hP X T hT (deltaOperator P n) = deltaOperator P n := by
  apply hom_ext_of_doubleCoset P X n _ _
    (conjugate_fixed_support a P hP X T hT n hn _ (delta_mem P n)) (delta_mem P n)
  apply LinearMap.ext
  intro v
  have hback : a.symm n = n := by
    apply a.injective
    rw [a.apply_symm_apply, hn]
  rw [conjugate_kernel, hback, kernel_delta, kernel_delta]
  simp

/-- Whole-cell coverage is explicit; fixed simple representatives alone are
not substituted for the published actual Bruhat decomposition. -/
theorem commutes (rep : Cell P → G)
    (hcell : ∀ c, cellOf P (rep c) = c) (hfixed : ∀ c, a (rep c) = rep c)
    (A : End) (x : CP) : E (A x) = A (E x) := by
  have hgen (c : Cell P) : conjugate a P hP X T hT (basis P c) = basis P c := by
    rw [basis_apply]
    have he : cellGenerator P c = deltaOperator P (rep c) :=
      delta_eq_of_cell P c.out (rep c) ((Quotient.out_eq c).trans (hcell c).symm)
    rw [he]
    exact delta_conjugate P a hP T (rep c) (hfixed c)
  let u : End →ₗ[ℂ] CP :=
    { toFun := fun B => E (B x)
      map_add' := fun B C => (E).map_add _ _
      map_smul' := fun c B => (E).map_smul _ _ }
  let v : End →ₗ[ℂ] CP :=
    { toFun := fun B => B (E x)
      map_add' := fun B C => rfl
      map_smul' := fun c B => rfl }
  have huv : u = v := (basis P).ext fun c => by
    have h := congrArg (fun B : End => B (E x)) (hgen c)
    change E ((basis P c) ((E).symm (E x))) = (basis P c) (E x) at h
    change E ((basis P c) x) = (basis P c) (E x)
    simpa only [(E).symm_apply_apply] using h
  exact congrArg (fun B : End →ₗ[ℂ] CP => B A) huv

end Feit.TrialityTrivialKernelFixedCellsR56
