import Feit.FiniteModelLangGeneralWitnessR11
import Feit.LangCarrierSourceR11

/-! WORK ONLY: the literal carrier and prescribed character from the SAME
finite-model Lang witness over an arbitrary algebraically closed field.
The two general-field universal background statements are
explicit parameters, not registered or inhabited by this module. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.FiniteModelLangGeneralCarrierR11
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open FiniteModelSteinbergGeneralR11 LangCarrierGeometryR11

variable (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)

/-- One actual Lang witness gives the whole carrier geometry and, for every
original line and compatible scalar, the unique prescribed carrier line.
All coordinates use this same witness; the positive-period case includes 1. -/
theorem exists_carrier (hLang : LangStatement) (hFinite : FiniteFixedStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma) (r : ℕ) (hr : 0 < r)
    (L0 : Subgroup (base L ⟶ G.X)) [IsMulCommutative L0]
    (hL0 : ∀ l : L0, pointEnd L sigma l.val = l.val) (n : L0)
    (horder : orderOf (EndomorphismFixedPeriodR11.automorphism
      (pointEnd L sigma) r hr) = r) :
    letI : Finite (EndomorphismFixedPeriodR11.fixed (pointEnd L sigma) r) :=
      FiniteModelLangGeneralWitnessR11.fixed_finite
        (F := F) (L := L) (G := G) (sigma := sigma) hFinite hDomain r hr
    ∃ a : base L ⟶ G.X,
    ∃ ha : a⁻¹ * (pointEnd L sigma)^[r] a = n.val⁻¹,
      let h := element (pointEnd L sigma) r hr L0 hL0 n a ha
      let L' := lower (pointEnd L sigma) r hr L0 hL0 n a ha
      h.left.val = a * (pointEnd L sigma a)⁻¹ ∧
      h.right = CyclicAutomorphismAmbient.generatorAut
        (EndomorphismFixedPeriodR11.automorphism (pointEnd L sigma) r hr) ∧
      L' ≤ normal (pointEnd L sigma) r hr ∧
      (∀ l : L0,
        (lowerEquiv (pointEnd L sigma) r hr L0 hL0 n a ha l).val.left.val =
          a * l.val * a⁻¹) ∧
      h ∈ Subgroup.centralizer (L' : Set (Ambient (pointEnd L sigma) r hr)) ∧
      h ^ r = (lowerEquiv (pointEnd L sigma) r hr L0 hL0 n a ha n :
        Ambient (pointEnd L sigma) r hr) ∧
      CyclicNormCarrier.carrier L' h ⊓ normal (pointEnd L sigma) r hr = L' ∧
      ∀ (lambda0 : L0 →* ℂˣ) (alpha : ℂ),
        alpha ^ r = (lambda0 n : ℂ) →
        ∃! Y : CyclicNormCarrier.carrier L' h →* ℂˣ,
          (∀ l : L0, Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier L' h)
            (lowerEquiv (pointEnd L sigma) r hr L0 hL0 n a ha l)) = lambda0 l) ∧
          (Y (CyclicNormCarrier.generator L' h) : ℂ) = alpha := by
  letI : Finite (EndomorphismFixedPeriodR11.fixed (pointEnd L sigma) r) :=
    FiniteModelLangGeneralWitnessR11.fixed_finite
      (F := F) (L := L) (G := G) (sigma := sigma) hFinite hDomain r hr
  let hw := FiniteModelLangGeneralWitnessR11.exists_lang_witness
    (F := F) (L := L) (G := G) (sigma := sigma) hLang hDomain r hr n.val
  let a : base L ⟶ G.X := Classical.choose hw
  have ha : a⁻¹ * (pointEnd L sigma)^[r] a = n.val⁻¹ := Classical.choose_spec hw
  refine ⟨a, ha,
    element_left (pointEnd L sigma) r hr L0 hL0 n a ha,
    element_right (pointEnd L sigma) r hr L0 hL0 n a ha,
    lower_le_normal (pointEnd L sigma) r hr L0 hL0 n a ha,
    lowerEquiv_left (pointEnd L sigma) r hr L0 hL0 n a ha,
    element_centralizes (pointEnd L sigma) r hr L0 hL0 n a ha,
    element_power (pointEnd L sigma) r hr L0 hL0 n a ha,
    carrier_intersection (pointEnd L sigma) r hr L0 hL0 n a ha horder, ?_⟩
  intro lambda0 alpha halpha
  exact (LangCarrierSourceR11.source_carrier
    (pointEnd L sigma) r hr L0 hL0 n a ha horder lambda0 alpha halpha).2

end Feit.FiniteModelLangGeneralCarrierR11
