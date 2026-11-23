import Feit.ImportedLinearAlgebraRootSystemBaseR14
import Feit.ImportedLinearAlgebraRootSystemWeylGroupR14

/-! The root calculation in the moving-pair gallery induction.
The Weyl action and positivity are those of the same actual root pairing.
The gallery sign certificates and Gamma covariance below are explicit
intermediate obligations; their geometric construction is not asserted here.
No intertwining composition, inverse, or period is a premise or conclusion. -/
noncomputable section
namespace Feit.CarterMovingGalleryRootTraceR14

variable {I X Y : Type*} [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y] (P : RootPairing I ℚ X Y) (b : P.Base)

theorem inverse_product_apply (p v : P.weylGroup) (a : I) :
    P.weylGroupToPerm ((p * v)⁻¹) a =
      P.weylGroupToPerm v⁻¹ (P.weylGroupToPerm p⁻¹ a) := by
  rw [mul_inv_rev, map_mul]
  rfl

theorem inverse_cancel_apply (w : P.weylGroup) (a : I) :
    P.weylGroupToPerm w (P.weylGroupToPerm w⁻¹ a) = a := by
  rw [map_inv]
  exact (P.weylGroupToPerm w).apply_symm_apply a

theorem mem_current_iff (w : P.weylGroup) (Gamma GammaCurrent : Set I)
    (hcov : ∀ i, P.weylGroupToPerm w i ∈ GammaCurrent ↔ i ∈ Gamma)
    (a : I) : a ∈ GammaCurrent ↔ P.weylGroupToPerm w⁻¹ a ∈ Gamma := by
  have h := hcov (P.weylGroupToPerm w⁻¹ a)
  rwa [inverse_cancel_apply] at h

theorem canceled_root (w v p : P.weylGroup) (a : I)
    (Gamma GammaV : Set I)
    (hcov : ∀ i, P.weylGroupToPerm v i ∈ GammaV ↔ i ∈ Gamma)
    (hpos : b.IsPos (P.weylGroupToPerm p⁻¹ a))
    (hinv : ¬ b.IsPos (P.weylGroupToPerm w (P.weylGroupToPerm p⁻¹ a)))
    (hno : ∀ beta ∈ GammaV, b.IsPos beta →
      ¬ b.IsPos (P.weylGroupToPerm w beta) → b.IsPos (P.weylGroupToPerm v⁻¹ beta))
    (hneg : ¬ b.IsPos (P.weylGroupToPerm ((p * v)⁻¹) a)) :
    P.weylGroupToPerm ((p * v)⁻¹) a ∉ Gamma := by
  intro hmem
  have hbeta : P.weylGroupToPerm p⁻¹ a ∈ GammaV := by
    have h := (hcov (P.weylGroupToPerm ((p * v)⁻¹) a)).2 hmem
    rwa [inverse_product_apply, inverse_cancel_apply] at h
  apply hneg
  rw [inverse_product_apply]
  exact hno _ hbeta hpos hinv

/-- The original-pair root need not be simple. Transport its nonmembership
back to the actual current pair before applying a local wall formula. -/
theorem canceled_root_and_wall (w v p : P.weylGroup) (a : I)
    (Gamma GammaV GammaCurrent : Set I)
    (hcov : ∀ i, P.weylGroupToPerm v i ∈ GammaV ↔ i ∈ Gamma)
    (hcurrent : ∀ i, P.weylGroupToPerm (p * v) i ∈ GammaCurrent ↔ i ∈ Gamma)
    (hpos : b.IsPos (P.weylGroupToPerm p⁻¹ a))
    (hinv : ¬ b.IsPos (P.weylGroupToPerm w (P.weylGroupToPerm p⁻¹ a)))
    (hno : ∀ beta ∈ GammaV, b.IsPos beta →
      ¬ b.IsPos (P.weylGroupToPerm w beta) → b.IsPos (P.weylGroupToPerm v⁻¹ beta))
    (hneg : ¬ b.IsPos (P.weylGroupToPerm ((p * v)⁻¹) a)) :
    P.weylGroupToPerm ((p * v)⁻¹) a ∉ Gamma ∧ a ∉ GammaCurrent := by
  have h := canceled_root P b w v p a Gamma GammaV hcov hpos hinv hno hneg
  refine ⟨h, ?_⟩
  intro ha
  exact h ((mem_current_iff P (p * v) Gamma GammaCurrent hcurrent a).mp ha)

/-- For the list t_1,...,t_k, the jth prefix is t_j * ... * t_1. -/
def «prefix» (word : List P.weylGroup) (j : ℕ) : P.weylGroup :=
  (word.take j).reverse.prod

theorem prefix_zero (word : List P.weylGroup) : «prefix» P word 0 = 1 := by
  simp [«prefix»]

theorem prefix_cons_succ (t : P.weylGroup) (word : List P.weylGroup) (j : ℕ) :
    «prefix» P (t :: word) (j + 1) = «prefix» P word j * t := by
  simp [«prefix», List.prod_append]

/-- Finite-word specialization. For a genuine relative-wall gallery, the
positive/inverted-root certificates must be derived from its reduced geometry.
This theorem neither constructs those certificates nor assumes a gallery law. -/
theorem gallery_canceled (word : List P.weylGroup) (v : P.weylGroup)
    (a : Fin word.length → I) (Gamma GammaV : Set I)
    (GammaCurrent : Fin word.length → Set I)
    (hcov : ∀ i, P.weylGroupToPerm v i ∈ GammaV ↔ i ∈ Gamma)
    (hcurrent : ∀ (j : Fin word.length) i, P.weylGroupToPerm («prefix» P word j * v) i ∈ GammaCurrent j ↔
      i ∈ Gamma)
    (hpos : ∀ j : Fin word.length, b.IsPos (P.weylGroupToPerm («prefix» P word j)⁻¹ (a j)))
    (hinv : ∀ j : Fin word.length, ¬ b.IsPos (P.weylGroupToPerm («prefix» P word word.length)
      (P.weylGroupToPerm («prefix» P word j)⁻¹ (a j))))
    (hno : ∀ beta ∈ GammaV, b.IsPos beta →
      ¬ b.IsPos (P.weylGroupToPerm («prefix» P word word.length) beta) →
      b.IsPos (P.weylGroupToPerm v⁻¹ beta)) :
    ∀ j : Fin word.length, ¬ b.IsPos (P.weylGroupToPerm ((«prefix» P word j * v)⁻¹) (a j)) →
      P.weylGroupToPerm ((«prefix» P word j * v)⁻¹) (a j) ∉ Gamma ∧
        a j ∉ GammaCurrent j := by
  intro j hneg
  exact canceled_root_and_wall P b («prefix» P word word.length) v («prefix» P word j)
    (a j) Gamma GammaV (GammaCurrent j) hcov (hcurrent j) (hpos j) (hinv j) hno hneg

end Feit.CarterMovingGalleryRootTraceR14
