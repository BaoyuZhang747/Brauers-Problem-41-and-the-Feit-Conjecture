import Feit.CenteredScalarCentralizerPairR6
import Feit.HeisenbergProjectorNormalizationR4

/-!
The centralizer Heisenberg datum is derived from the actual centered factor
pairs. In particular the radical witness is supported in one offending
coordinate. The resulting eta_H is constructed, rather than assumed, and
normalizes the literal original theta average. The shifted ambient Xi is
kept as a function; its pairing is not asserted nonzero or rational.

Draft prepared under compiler hold; no passed proof receipt exists yet.
-/

noncomputable section
open scoped BigOperators Classical commutatorElement
set_option backward.isDefEq.respectTransparency false

namespace Feit.CenteredScalarCentralizerHeisenbergR6
open CenteredJordanSumR2 CenteredLinearScalarCentralizerR5
open CenteredScalarFiberCoordinatesR5 CenteredScalarCentralizerPairR6
open WeightedZeroGradeBlocksR3 WeightedUnipotentThetaInvarianceR2

variable (K : Type) [Field K] [Finite K] {S : Type} [Fintype S] [DecidableEq S]
  (lengths : S → ℕ) (s₀ : S)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

theorem product_invariant (u : ProductFirst K lengths s₀) (n : productNormal K lengths s₀) :
    productTheta K lengths s₀ p (conjugationAction (productNormal K lengths s₀) u n) =
      productTheta K lengths s₀ p n := by
  simp only [productTheta, MonoidHom.finsetProd_apply, MonoidHom.comp_apply]
  apply Finset.prod_congr rfl
  intro a _
  have he : normalCoordinate K lengths s₀ a
      (conjugationAction (productNormal K lengths s₀) u n) =
        conjugationAction (CenteredUnipotentHeisenbergR2.normal K (fiberLengths lengths s₀ a))
          (u a) (normalCoordinate K lengths s₀ a n) := by
    apply Subtype.ext
    rfl
  rw [he]
  exact CenteredUnipotentHeisenbergR2.theta_invariant K (fiberLengths lengths s₀ a) p _ _

theorem product_commutator_mem (u v : ProductFirst K lengths s₀) :
    ⁅u, v⁆ ∈ productNormal K lengths s₀ := by
  rw [mem_productNormal_iff]
  intro a
  exact CenteredUnipotentHeisenbergR2.commutator_mem_normal K (fiberLengths lengths s₀ a) (u a) (v a)

theorem product_theta_commutator (u v : ProductFirst K lengths s₀) :
    productTheta K lengths s₀ p ⟨⁅u, v⁆, product_commutator_mem K lengths s₀ u v⟩ =
      ∏ a : Weight (color lengths s₀),
        CenteredUnipotentHeisenbergR2.theta K (fiberLengths lengths s₀ a) p
          ⟨⁅u a, v a⁆,
            CenteredUnipotentHeisenbergR2.commutator_mem_normal K (fiberLengths lengths s₀ a) (u a) (v a)⟩ := by
  simp only [productTheta, MonoidHom.finsetProd_apply, MonoidHom.comp_apply]
  apply Finset.prod_congr rfl
  intro a _
  rfl

/-- An actual outside coordinate supplies the radical witness; no global
radical or character-value premise is supplied. -/
theorem product_radical (u : ProductFirst K lengths s₀)
    (hu : u ∉ productNormal K lengths s₀) :
    ∃ v : ProductFirst K lengths s₀,
      productTheta K lengths s₀ p ⟨⁅u, v⁆, product_commutator_mem K lengths s₀ u v⟩ ≠ 1 := by
  have hout : ¬ ∀ a, u a ∈ normalSecond (K := K) (weights (fiberLengths lengths s₀ a)) :=
    fun h => hu ((mem_productNormal_iff K lengths s₀ u).mpr h)
  obtain ⟨a, ha⟩ := not_forall.mp hout
  obtain ⟨vₐ, hvₐ⟩ := CenteredUnipotentHeisenbergR2.theta_radical K (fiberLengths lengths s₀ a) p (u a) ha
  let v : ProductFirst K lengths s₀ := Function.update 1 a vₐ
  refine ⟨v, ?_⟩
  rw [product_theta_commutator]
  have he : (∏ b : Weight (color lengths s₀),
      CenteredUnipotentHeisenbergR2.theta K (fiberLengths lengths s₀ b) p
        ⟨⁅u b, v b⁆,
          CenteredUnipotentHeisenbergR2.commutator_mem_normal K (fiberLengths lengths s₀ b) (u b) (v b)⟩) =
      CenteredUnipotentHeisenbergR2.theta K (fiberLengths lengths s₀ a) p
        ⟨⁅u a, vₐ⁆,
          CenteredUnipotentHeisenbergR2.commutator_mem_normal K (fiberLengths lengths s₀ a) (u a) vₐ⟩ := by
    rw [Finset.prod_eq_single a]
    · simp [v]
    · intro b _ hba
      have hv : v b = 1 := by simp [v, Function.update_of_ne hba]
      have hc : (⟨⁅u b, v b⁆,
          CenteredUnipotentHeisenbergR2.commutator_mem_normal K (fiberLengths lengths s₀ b) (u b) (v b)⟩ :
          CenteredUnipotentHeisenbergR2.normal K (fiberLengths lengths s₀ b)) = 1 := by
        apply Subtype.ext
        simp [hv]
      rw [hc, map_one]
    · simp
  rw [he]
  exact hvₐ

variable (x : Kˣ) (hx : x ≠ 1)

include hx in
theorem centralizer_invariant
    (u : centralizer K lengths s₀ x 1 zero_lt_one) (n : centralizerNormal K lengths s₀ x) :
    centralizerTheta K lengths s₀ p x (conjugationAction (centralizerNormal K lengths s₀ x) u n) =
      centralizerTheta K lengths s₀ p x n :=
  FiniteHeisenbergIsomorphismR3.target_invariant _ _ (upperEquiv K lengths s₀ x hx)
    (upperEquiv_mem_normal K lengths s₀ x hx) _ _ (theta_transport K lengths s₀ p x hx)
    (product_invariant K lengths s₀ p) u n

include hx in
theorem centralizer_commutator_mem
    (u v : centralizer K lengths s₀ x 1 zero_lt_one) :
    ⁅u, v⁆ ∈ centralizerNormal K lengths s₀ x :=
  FiniteHeisenbergIsomorphismR3.target_commutator_mem _ _ (upperEquiv K lengths s₀ x hx)
    (upperEquiv_mem_normal K lengths s₀ x hx) (product_commutator_mem K lengths s₀) u v

theorem centralizer_radical (u : centralizer K lengths s₀ x 1 zero_lt_one)
    (hu : u ∉ centralizerNormal K lengths s₀ x) :
    ∃ v : centralizer K lengths s₀ x 1 zero_lt_one,
      centralizerTheta K lengths s₀ p x
        ⟨⁅u, v⁆, centralizer_commutator_mem K lengths s₀ x hx u v⟩ ≠ 1 :=
  FiniteHeisenbergIsomorphismR3.target_radical _ _ (upperEquiv K lengths s₀ x hx)
    (upperEquiv_mem_normal K lengths s₀ x hx) _ _ (theta_transport K lengths s₀ p x hx)
    (product_commutator_mem K lengths s₀) (product_radical K lengths s₀ p) u hu

/-- Genuine irreducible eta_H on the actual scalar centralizer in U1. -/
def etaH : Irr (centralizer K lengths s₀ x 1 zero_lt_one) :=
  FiniteHeisenbergCharacterR2.character (centralizerNormal K lengths s₀ x)
    (centralizerTheta K lengths s₀ p x) (centralizer_invariant K lengths s₀ p x hx)
    (centralizer_commutator_mem K lengths s₀ x hx) (centralizer_radical K lengths s₀ p x hx)

theorem etaH_liesAbove : Irr.LiesAbove (centralizerNormal K lengths s₀ x).subtype
    (FiniteHeisenbergCharacterR2.line (centralizerNormal K lengths s₀ x)
      (centralizerTheta K lengths s₀ p x)) (etaH K lengths s₀ p x hx) :=
  FiniteHeisenbergCharacterR2.character_liesAbove _ _ _ _ _

theorem etaH_on_normal (n : centralizerNormal K lengths s₀ x) :
    etaH K lengths s₀ p x hx n.val = ((etaH K lengths s₀ p x hx).degree : ℂ) *
      (centralizerTheta K lengths s₀ p x n : ℂ) :=
  FiniteHeisenbergCharacterR2.character_on_normal _ _ _ _ _ n

theorem etaH_off_normal (u : centralizer K lengths s₀ x 1 zero_lt_one)
    (hu : u ∉ centralizerNormal K lengths s₀ x) : etaH K lengths s₀ p x hx u = 0 :=
  FiniteHeisenbergCharacterR2.character_off_normal _ _ _ _ _ u hu

theorem etaH_degree_sq : (etaH K lengths s₀ p x hx).degree ^ 2 =
    (centralizerNormal K lengths s₀ x).index :=
  FiniteHeisenbergCharacterR2.character_degree_sq _ _ _ _ _

local instance : Fintype (centralizer K lengths s₀ x 1 zero_lt_one) := Fintype.ofFinite _
local instance : Fintype (centralizerNormal K lengths s₀ x) := Fintype.ofFinite _

theorem original_theta_average (f : centralizer K lengths s₀ x 1 zero_lt_one → ℂ) :
    (Nat.card (centralizerNormal K lengths s₀ x) : ℂ)⁻¹ *
      ∑ n : centralizerNormal K lengths s₀ x, (centralizerTheta K lengths s₀ p x n⁻¹ : ℂ) * f n.val =
        ((etaH K lengths s₀ p x hx).degree : ℂ) *
          characterInnerProduct (etaH K lengths s₀ p x hx : _ → ℂ) f :=
  HeisenbergProjectorNormalizationR4.theta_average_eq_degree_mul_pairing _ _ _ _ _ f

theorem degree_factor_pos : (0 : ℚ) < (etaH K lengths s₀ p x hx).degree := by
  exact_mod_cast (etaH K lengths s₀ p x hx).degree_pos

/-- The actual ambient character remains unchanged. This shifted function
is not asserted to be an ordinary character of the centralizer. -/
def shiftedAmbient (Ξ : Irr (Matrix (Index lengths) (Index lengths) K)ˣ) :
    centralizer K lengths s₀ x 1 zero_lt_one → ℂ :=
  fun u => Ξ (CenteredLinearScalarElementR5.scalarHom K lengths s₀ x * u.val.val)

theorem ambient_theta_average (Ξ : Irr (Matrix (Index lengths) (Index lengths) K)ˣ) :
    (Nat.card (centralizerNormal K lengths s₀ x) : ℂ)⁻¹ *
      ∑ n : centralizerNormal K lengths s₀ x, (centralizerTheta K lengths s₀ p x n⁻¹ : ℂ) *
        Ξ (CenteredLinearScalarElementR5.scalarHom K lengths s₀ x * n.val.val.val) =
          ((etaH K lengths s₀ p x hx).degree : ℂ) *
            characterInnerProduct (etaH K lengths s₀ p x hx : _ → ℂ)
              (shiftedAmbient K lengths s₀ x Ξ) :=
  original_theta_average K lengths s₀ p x hx (shiftedAmbient K lengths s₀ x Ξ)

end Feit.CenteredScalarCentralizerHeisenbergR6
