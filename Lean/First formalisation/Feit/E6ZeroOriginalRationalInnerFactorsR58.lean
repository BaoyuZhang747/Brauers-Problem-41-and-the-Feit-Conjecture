import Feit.E6ZeroOriginalComponentUnipotentsR58
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Group

/-! The original neutral-split component application. The algebraic maps below
are the SAME torus-preserving maps of the actual adjoint A2 factors, with their
full character-lattice pullbacks. GM1.3.12 compares those maps; GM1.4.24 supplies
the coherent F-compatible choices. The rationality of their inner representatives
is derived on geometric points before restricting to the original finite groups.
The first Step7 basis uses the inverse normalizer representative in the positive
coordinate map, in accordance with GM1.3.1's character-pullback convention.
Actual parameter/root/F/pinning and canonical-27 interpretation remain separate.
No finite central-quotient surjectivity or new labelled family is introduced. -/
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Feit.E6ZeroOriginalRationalInnerFactorsR58

open E6ZeroOriginalComponentDiagramR58 E6ZeroOriginalComponentUnipotentsR58
  E6ZeroCyclicLabelsR53

/-- Literal ordered-root correspondence for the same component permutation. -/
def Matches (z : Equiv.Perm (Fin 7)) (i j : Fin 3) : Prop :=
  ∀ k : Fin 2, z (orderedFactor i k) = orderedFactor j k

private theorem matching_next (z : Equiv.Perm (Fin 7))
    (hgraph : ∀ i j, adjacent i j → adjacent (z i) (z j))
    (hcube : ∀ i, z (z (z i)) = i) (hzero : z 0 = 1)
    (i j : Fin 3) (hmatch : Matches z i j) : j = i + 1 := by
  have hi : Function.Injective (fun r : Fin 3 => orderedFactor r 0) := by decide
  apply hi
  exact (hmatch 0).symm.trans (original_component_ordered_factors z hgraph hcube hzero i 0)

private theorem inner_fixed {G : Type*} [Group G] (F : G →* G)
    (hF : Function.Surjective F)
    (hcenter : ∀ t : G, (∀ x : G, t * x = x * t) → t = 1)
    (beta : MulAut G) (hcommute : ∀ x, F (beta x) = beta (F x))
    (t : G) (hinner : ∀ x, beta x = t * x * t⁻¹) : F t = t := by
  have hc (x : G) : F t * x * (F t)⁻¹ = t * x * t⁻¹ := by
    obtain ⟨y, rfl⟩ := hF x
    calc
      F t * F y * (F t)⁻¹ = F (t * y * t⁻¹) := by simp only [map_mul, map_inv]
      _ = F (beta y) := congrArg F (hinner y).symm
      _ = beta (F y) := hcommute y
      _ = t * F y * t⁻¹ := hinner (F y)
  let u := t⁻¹ * F t
  have hu (x : G) : u * x * u⁻¹ = x := by
    calc
      u * x * u⁻¹ = t⁻¹ * (F t * x * (F t)⁻¹) * t := by dsimp [u]; group
      _ = t⁻¹ * (t * x * t⁻¹) * t := by rw [hc]
      _ = x := by group
  have hu1 : u = 1 := hcenter u (fun x => by
    have h := congrArg (fun y => y * u) (hu x)
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using h)
  calc
    F t = t * (t⁻¹ * F t) := by group
    _ = t := by change t * u = t; rw [hu1, mul_one]

variable {V Vbar A Abar X Iso : Type*}
  [Group V] [Group Vbar] [Group A] [Group Abar]
  [AddCommGroup X] [Module ℤ X]
  (FA : Abar →* Abar) (hFA : Function.Surjective FA)
  (hcenter : ∀ t : Abar, (∀ x : Abar, t * x = x * t) → t = 1)
  (eA : A ≃* FA.eqLocus (MonoidHom.id Abar))
  (vPoint : V →* Vbar) (a0 : MulAut V) (aBar : MulAut Vbar)
  (haPoint : ∀ v, vPoint (a0 v) = aBar (vPoint v))
  (pi : Fin 3 → V →* A) (piBar : Fin 3 → Vbar →* Abar)
  (hpi : ∀ i v, (eA (pi i v)).val = piBar i (vPoint v))
  (torus : Subgroup Abar) (pointAut : Iso → MulAut Abar)
  (rootPullback : Iso → X →ₗ[ℤ] X) (rootBasis : Module.Basis (Fin 2) ℤ X)
  (identity : Iso) (hidentityPoint : ∀ x, pointAut identity x = x)
  (hidentityRoot : rootPullback identity = LinearMap.id)
  (hGM : ∀ beta gamma : Iso, rootPullback beta = rootPullback gamma →
    ∃ t : Abar, t ∈ torus ∧ ∀ x, pointAut beta x = pointAut gamma (t * x * t⁻¹))
  (z : Equiv.Perm (Fin 7))
  (hgraph : ∀ i j, adjacent i j → adjacent (z i) (z j))
  (hcube : ∀ i, z (z (z i)) = i) (hzero : z 0 = 1)
  (beta : ∀ i j : Fin 3, Matches z i j → Iso)
  (hfactorPoint : ∀ i j hm x, piBar j (aBar x) = pointAut (beta i j hm) (piBar i x))
  (hfactorRoot : ∀ i j hm k, rootPullback (beta i j hm) (rootBasis k) = rootBasis k)
  (hfactorF : ∀ i j hm x, FA (pointAut (beta i j hm) x) = pointAut (beta i j hm) (FA x))
  (stepPi : Fin 3 → V →* A)
  (basisMap basisReference : Fin 3 → Iso)
  (basisInverseRepresentative : Fin 3 → Abar)
  (hreferencePoint : ∀ i x, pointAut (basisReference i) x =
    basisInverseRepresentative i * x * (basisInverseRepresentative i)⁻¹)
  (hbasisRoot : ∀ i k, rootPullback (basisMap i) (rootBasis k) =
    rootPullback (basisReference i) (rootBasis k))
  (hbasisF : ∀ i x, FA (pointAut (basisMap i) x) = pointAut (basisMap i) (FA x))
  (hbasisPoint : ∀ i v, (eA (stepPi i v)).val = pointAut (basisMap i) ((eA (pi i v)).val))
  (unipotentsV : Set (Irr V)) (theta : Fin 3 → Irr A)
  (labelsV : Triple 3 → unipotentsV)
  (hStepProduct : ∀ i v, (labelsV i).val v =
    theta i.1 (stepPi 0 v) * theta i.2.1 (stepPi 1 v) * theta i.2.2 (stepPi 2 v))

include hFA hcenter haPoint hpi hidentityPoint hidentityRoot hGM
  hgraph hcube hzero hfactorPoint hfactorRoot hfactorF
  hreferencePoint hbasisRoot hbasisF hbasisPoint hStepProduct in
/-- The original algebraic comparison yields rational factor corrections, while
the first-basis change preserves the SAME Step7 product character. -/
theorem original_rational_factor_square :
    ∃ inner : Fin 3 → A,
      (∀ i j : Fin 3, Matches z i j → ∀ v : V,
        pi j (a0 v) = inner i * pi i v * (inner i)⁻¹) ∧
      (∀ i v, (labelsV i).val v =
        theta i.1 (pi 0 v) * theta i.2.1 (pi 1 v) * theta i.2.2 (pi 2 v)) := by
  classical
  have cycle (i : Fin 3) : Matches z i (i + 1) :=
    fun k => original_component_ordered_factors z hgraph hcube hzero i k
  have hfull (i : Fin 3) : rootPullback (beta i (i + 1) (cycle i)) =
      rootPullback identity := by
    apply rootBasis.ext
    intro k
    rw [hidentityRoot]
    exact hfactorRoot i (i + 1) (cycle i) k
  choose t htT ht using (fun i => hGM (beta i (i + 1) (cycle i)) identity (hfull i))
  have htInner (i : Fin 3) (x : Abar) :
      pointAut (beta i (i + 1) (cycle i)) x = t i * x * (t i)⁻¹ := by
    simpa only [hidentityPoint] using ht i x
  have htFixed (i : Fin 3) : FA (t i) = t i :=
    inner_fixed FA hFA hcenter _ (hfactorF i (i + 1) (cycle i)) (t i) (htInner i)
  let inner (i : Fin 3) : A := eA.symm ⟨t i, htFixed i⟩
  have hinnerVal (i : Fin 3) : (eA (inner i)).val = t i :=
    congrArg Subtype.val (eA.apply_symm_apply ⟨t i, htFixed i⟩)
  have hcoordinate : ∀ i j : Fin 3, Matches z i j → ∀ v : V,
      pi j (a0 v) = inner i * pi i v * (inner i)⁻¹ := by
    intro i j hm v
    have hj := matching_next z hgraph hcube hzero i j hm
    subst j
    apply eA.injective
    simp only [map_mul, map_inv]
    apply Subtype.ext
    change (eA (pi (i + 1) (a0 v))).val =
      (eA (inner i)).val * (eA (pi i v)).val * ((eA (inner i)).val)⁻¹
    rw [hpi, haPoint, hfactorPoint i (i + 1) (cycle i), htInner, hinnerVal, hpi]
  have hbFull (i : Fin 3) : rootPullback (basisMap i) = rootPullback (basisReference i) :=
    rootBasis.ext (hbasisRoot i)
  choose b hbT hb using (fun i => hGM (basisMap i) (basisReference i) (hbFull i))
  let r (i : Fin 3) := basisInverseRepresentative i * b i
  have hrInner (i : Fin 3) (x : Abar) : pointAut (basisMap i) x = r i * x * (r i)⁻¹ := by
    rw [hb i x, hreferencePoint]
    dsimp [r]
    group
  have hrFixed (i : Fin 3) : FA (r i) = r i :=
    inner_fixed FA hFA hcenter _ (hbasisF i) (r i) (hrInner i)
  let rFinite (i : Fin 3) : A := eA.symm ⟨r i, hrFixed i⟩
  have hrVal (i : Fin 3) : (eA (rFinite i)).val = r i :=
    congrArg Subtype.val (eA.apply_symm_apply ⟨r i, hrFixed i⟩)
  have hstep (i : Fin 3) (v : V) :
      stepPi i v = rFinite i * pi i v * (rFinite i)⁻¹ := by
    apply eA.injective
    simp only [map_mul, map_inv]
    apply Subtype.ext
    change (eA (stepPi i v)).val =
      (eA (rFinite i)).val * (eA (pi i v)).val * ((eA (rFinite i)).val)⁻¹
    rw [hbasisPoint, hrInner, hrVal]
  refine ⟨inner, hcoordinate, ?_⟩
  intro i v
  simpa only [hstep, Irr.apply_conj] using hStepProduct i v

variable {U : Type*} [Group U] (unipotentsU : Set (Irr U))
  (actionV : Subgroup.zpowers z →* Equiv.Perm unipotentsV)
  (hpositive : ∀ (psi : unipotentsV) (v : V),
    (actionV (componentGenerator z) psi).val v = psi.val (a0 v))
  (q : U →* V) (pullback : unipotentsV ≃ unipotentsU)
  (hpullback : ∀ (psi : unipotentsV) (x : U), (pullback psi).val x = psi.val (q x))
  (unipotent : Triple 3 → Irr U)
  (hlabels : ∀ i, (pullback (labelsV i)).val = unipotent i)

include hFA hcenter haPoint hpi hidentityPoint hidentityRoot hGM
  hgraph hfactorPoint hfactorRoot hfactorF
  hreferencePoint hbasisRoot hbasisF hbasisPoint hStepProduct hpositive hpullback hlabels in
/-- The original component field, with rational corrections and basis transport
derived from the same geometric maps. The original unipotent labels are retained. -/
theorem original_factor_action_from_geometric_factors
    (c : Subgroup.zpowers z) (i : Triple 3) (u : unipotentsU)
    (hu : u.val = unipotent i) :
    (transportedAction pullback actionV c u).val =
      unipotent ((rot^[(componentCode z hcube hzero c).val]) i) := by
  obtain ⟨inner, hcoordinate, hproduct⟩ := original_rational_factor_square
    (FA := FA) (hFA := hFA) (hcenter := hcenter) (eA := eA)
    (vPoint := vPoint) (a0 := a0) (aBar := aBar) (haPoint := haPoint)
    (pi := pi) (piBar := piBar) (hpi := hpi) (torus := torus)
    (pointAut := pointAut) (rootPullback := rootPullback) (rootBasis := rootBasis)
    (identity := identity) (hidentityPoint := hidentityPoint) (hidentityRoot := hidentityRoot)
    (hGM := hGM) (z := z) (hgraph := hgraph) (hcube := hcube) (hzero := hzero)
    (beta := beta) (hfactorPoint := hfactorPoint) (hfactorRoot := hfactorRoot) (hfactorF := hfactorF)
    (stepPi := stepPi) (basisMap := basisMap) (basisReference := basisReference)
    (basisInverseRepresentative := basisInverseRepresentative)
    (hreferencePoint := hreferencePoint) (hbasisRoot := hbasisRoot)
    (hbasisF := hbasisF) (hbasisPoint := hbasisPoint)
    (unipotentsV := unipotentsV) (theta := theta) (labelsV := labelsV) (hStepProduct := hStepProduct)
  exact E6ZeroOriginalComponentUnipotentsR58.original_factor_action
    unipotentsV unipotentsU z hgraph hcube hzero actionV a0 pi inner
    hcoordinate hpositive theta labelsV hproduct q pullback hpullback unipotent hlabels c i u hu

end Feit.E6ZeroOriginalRationalInnerFactorsR58
