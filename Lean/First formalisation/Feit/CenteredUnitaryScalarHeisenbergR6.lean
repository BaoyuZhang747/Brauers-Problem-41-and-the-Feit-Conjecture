import Feit.CenteredUnitaryScalarPairR6
import Feit.CenteredUnitaryHeisenbergR3
import Feit.HeisenbergProjectorNormalizationR4

/-!
Construct the actual unitary scalar-centralizer Heisenberg character from
centered fiber factors. A coordinate outside U2 supplies the radical witness;
the original F-valued trace character and its prime-field trace are preserved.
The theta average is normalized by the constructed character degree. This does
not evaluate that pairing or identify the later SU image and beta value.
-/

noncomputable section
open scoped BigOperators Classical commutatorElement
set_option backward.isDefEq.respectTransparency false

namespace Feit.CenteredUnitaryScalarHeisenbergR6
open CenteredJordanSumR2
open CenteredLinearScalarCentralizerR5 (color)
open CenteredUnitaryScalarCentralizerR3 (normOneUnits)
open CenteredScalarFiberCoordinatesR5 CenteredUnitaryScalarPairR6
open WeightedZeroGradeBlocksR3 WeightedUnipotentThetaInvarianceR2

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem product_invariant (u : ProductFirst F K hquad lengths s₀) (n : productNormal F K hquad lengths s₀) :
    productTheta F K hquad lengths s₀ p (conjugationAction (productNormal F K hquad lengths s₀) u n) =
      productTheta F K hquad lengths s₀ p n := by
  simp only [productTheta, MonoidHom.finsetProd_apply, MonoidHom.comp_apply]
  apply Finset.prod_congr rfl
  intro a _
  have he : normalCoordinate F K hquad lengths s₀ a
      (conjugationAction (productNormal F K hquad lengths s₀) u n) =
        conjugationAction (CenteredUnitaryThetaRadicalR3.normal F K hquad (fiberLengths lengths s₀ a))
          (u a) (normalCoordinate F K hquad lengths s₀ a n) := by
    apply Subtype.ext
    rfl
  rw [he]
  exact CenteredUnitaryThetaRadicalR3.theta_invariant F K hquad (fiberLengths lengths s₀ a) p _ _

theorem product_commutator_mem (u v : ProductFirst F K hquad lengths s₀) :
    ⁅u, v⁆ ∈ productNormal F K hquad lengths s₀ := by
  rw [mem_productNormal_iff]
  intro a
  exact CenteredUnitaryThetaRadicalR3.commutator_mem_normal F K hquad (fiberLengths lengths s₀ a) (u a) (v a)

theorem product_theta_commutator (u v : ProductFirst F K hquad lengths s₀) :
    productTheta F K hquad lengths s₀ p ⟨⁅u, v⁆, product_commutator_mem F K hquad lengths s₀ u v⟩ =
      ∏ a : Weight (color lengths s₀),
        CenteredUnitaryThetaRadicalR3.theta F K hquad (fiberLengths lengths s₀ a) p
          ⟨⁅u a, v a⁆,
            CenteredUnitaryThetaRadicalR3.commutator_mem_normal F K hquad (fiberLengths lengths s₀ a) (u a) (v a)⟩ := by
  simp only [productTheta, MonoidHom.finsetProd_apply, MonoidHom.comp_apply]
  apply Finset.prod_congr rfl
  intro a _
  rfl

/-- An actual outside coordinate supplies the radical witness; no global
radical or character-value premise is supplied. -/
theorem product_radical (u : ProductFirst F K hquad lengths s₀)
    (hu : u ∉ productNormal F K hquad lengths s₀) :
    ∃ v : ProductFirst F K hquad lengths s₀,
      productTheta F K hquad lengths s₀ p ⟨⁅u, v⁆, product_commutator_mem F K hquad lengths s₀ u v⟩ ≠ 1 := by
  have hout : ¬ ∀ a, u a ∈ CenteredUnitaryThetaRadicalR3.normal F K hquad (fiberLengths lengths s₀ a) :=
    fun h => hu ((mem_productNormal_iff F K hquad lengths s₀ u).mpr h)
  obtain ⟨a, ha⟩ := not_forall.mp hout
  obtain ⟨vₐ, hvₐ⟩ := CenteredUnitaryThetaRadicalR3.theta_radical F K hquad (fiberLengths lengths s₀ a) p (u a) ha
  let v : ProductFirst F K hquad lengths s₀ := Function.update 1 a vₐ
  refine ⟨v, ?_⟩
  rw [product_theta_commutator]
  have he : (∏ b : Weight (color lengths s₀),
      CenteredUnitaryThetaRadicalR3.theta F K hquad (fiberLengths lengths s₀ b) p
        ⟨⁅u b, v b⁆,
          CenteredUnitaryThetaRadicalR3.commutator_mem_normal F K hquad (fiberLengths lengths s₀ b) (u b) (v b)⟩) =
      CenteredUnitaryThetaRadicalR3.theta F K hquad (fiberLengths lengths s₀ a) p
        ⟨⁅u a, vₐ⁆,
          CenteredUnitaryThetaRadicalR3.commutator_mem_normal F K hquad (fiberLengths lengths s₀ a) (u a) vₐ⟩ := by
    rw [Finset.prod_eq_single a]
    · simp [v]
    · intro b _ hba
      have hv : v b = 1 := by simp [v, Function.update_of_ne hba]
      have hc : (⟨⁅u b, v b⁆,
          CenteredUnitaryThetaRadicalR3.commutator_mem_normal F K hquad (fiberLengths lengths s₀ b) (u b) (v b)⟩ :
          CenteredUnitaryThetaRadicalR3.normal F K hquad (fiberLengths lengths s₀ b)) = 1 := by
        apply Subtype.ext
        simp [hv]
      rw [hc, map_one]
    · simp
  rw [he]
  exact hvₐ

variable (x : normOneUnits F K hquad) (hx : x ≠ 1)

local instance : Finite
    (CenteredUnitaryScalarCentralizerR6.centralizer F K hquad lengths s₀ x 1 zero_lt_one) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

abbrev upperEquiv :=
  CenteredUnitaryScalarCentralizerR6.centralizerEquiv F K hquad lengths s₀ x hx 1 zero_lt_one

theorem upperEquiv_mem_normal (u : ProductFirst F K hquad lengths s₀) :
    upperEquiv F K hquad lengths s₀ x hx u ∈ centralizerNormal F K hquad lengths s₀ x ↔
      u ∈ productNormal F K hquad lengths s₀ := Iff.rfl

include hx in
theorem centralizer_invariant
    (u : CenteredUnitaryScalarCentralizerR6.centralizer F K hquad lengths s₀ x 1 zero_lt_one) (n : centralizerNormal F K hquad lengths s₀ x) :
    centralizerTheta F K hquad lengths s₀ p x (conjugationAction (centralizerNormal F K hquad lengths s₀ x) u n) =
      centralizerTheta F K hquad lengths s₀ p x n :=
  FiniteHeisenbergIsomorphismR3.target_invariant _ _ (upperEquiv F K hquad lengths s₀ x hx)
    (upperEquiv_mem_normal F K hquad lengths s₀ x hx) _ _ (theta_transport F K hquad lengths s₀ p x hx)
    (product_invariant F K hquad lengths s₀ p) u n

include hx in
theorem centralizer_commutator_mem
    (u v : CenteredUnitaryScalarCentralizerR6.centralizer F K hquad lengths s₀ x 1 zero_lt_one) :
    ⁅u, v⁆ ∈ centralizerNormal F K hquad lengths s₀ x :=
  FiniteHeisenbergIsomorphismR3.target_commutator_mem _ _ (upperEquiv F K hquad lengths s₀ x hx)
    (upperEquiv_mem_normal F K hquad lengths s₀ x hx) (product_commutator_mem F K hquad lengths s₀) u v

theorem centralizer_radical (u : CenteredUnitaryScalarCentralizerR6.centralizer F K hquad lengths s₀ x 1 zero_lt_one)
    (hu : u ∉ centralizerNormal F K hquad lengths s₀ x) :
    ∃ v : CenteredUnitaryScalarCentralizerR6.centralizer F K hquad lengths s₀ x 1 zero_lt_one,
      centralizerTheta F K hquad lengths s₀ p x
        ⟨⁅u, v⁆, centralizer_commutator_mem F K hquad lengths s₀ x hx u v⟩ ≠ 1 :=
  FiniteHeisenbergIsomorphismR3.target_radical _ _ (upperEquiv F K hquad lengths s₀ x hx)
    (upperEquiv_mem_normal F K hquad lengths s₀ x hx) _ _ (theta_transport F K hquad lengths s₀ p x hx)
    (product_commutator_mem F K hquad lengths s₀) (product_radical F K hquad lengths s₀ p) u hu

/-- Genuine irreducible eta_H on the actual scalar centralizer in U1. -/
def etaH : Irr (CenteredUnitaryScalarCentralizerR6.centralizer F K hquad lengths s₀ x 1 zero_lt_one) :=
  FiniteHeisenbergCharacterR2.character (centralizerNormal F K hquad lengths s₀ x)
    (centralizerTheta F K hquad lengths s₀ p x) (centralizer_invariant F K hquad lengths s₀ p x hx)
    (centralizer_commutator_mem F K hquad lengths s₀ x hx) (centralizer_radical F K hquad lengths s₀ p x hx)

theorem etaH_liesAbove : Irr.LiesAbove (centralizerNormal F K hquad lengths s₀ x).subtype
    (FiniteHeisenbergCharacterR2.line (centralizerNormal F K hquad lengths s₀ x)
      (centralizerTheta F K hquad lengths s₀ p x)) (etaH F K hquad lengths s₀ p x hx) :=
  FiniteHeisenbergCharacterR2.character_liesAbove _ _ _ _ _

theorem etaH_on_normal (n : centralizerNormal F K hquad lengths s₀ x) :
    etaH F K hquad lengths s₀ p x hx n.val = ((etaH F K hquad lengths s₀ p x hx).degree : ℂ) *
      (centralizerTheta F K hquad lengths s₀ p x n : ℂ) :=
  FiniteHeisenbergCharacterR2.character_on_normal _ _ _ _ _ n

theorem etaH_off_normal (u : CenteredUnitaryScalarCentralizerR6.centralizer F K hquad lengths s₀ x 1 zero_lt_one)
    (hu : u ∉ centralizerNormal F K hquad lengths s₀ x) : etaH F K hquad lengths s₀ p x hx u = 0 :=
  FiniteHeisenbergCharacterR2.character_off_normal _ _ _ _ _ u hu

theorem etaH_degree_sq : (etaH F K hquad lengths s₀ p x hx).degree ^ 2 =
    (centralizerNormal F K hquad lengths s₀ x).index :=
  FiniteHeisenbergCharacterR2.character_degree_sq _ _ _ _ _

local instance : Fintype (CenteredUnitaryScalarCentralizerR6.centralizer F K hquad lengths s₀ x 1 zero_lt_one) := Fintype.ofFinite _
local instance : Fintype (centralizerNormal F K hquad lengths s₀ x) := Fintype.ofFinite _

theorem original_theta_average (f : CenteredUnitaryScalarCentralizerR6.centralizer F K hquad lengths s₀ x 1 zero_lt_one → ℂ) :
    (Nat.card (centralizerNormal F K hquad lengths s₀ x) : ℂ)⁻¹ *
      ∑ n : centralizerNormal F K hquad lengths s₀ x, (centralizerTheta F K hquad lengths s₀ p x n⁻¹ : ℂ) * f n.val =
        ((etaH F K hquad lengths s₀ p x hx).degree : ℂ) *
          characterInnerProduct (etaH F K hquad lengths s₀ p x hx : _ → ℂ) f :=
  HeisenbergProjectorNormalizationR4.theta_average_eq_degree_mul_pairing _ _ _ _ _ f

theorem degree_factor_pos : (0 : ℚ) < (etaH F K hquad lengths s₀ p x hx).degree := by
  exact_mod_cast (etaH F K hquad lengths s₀ p x hx).degree_pos

end Feit.CenteredUnitaryScalarHeisenbergR6
