import Feit.ScalarExtensionHom
import Mathlib.RepresentationTheory.Coinduced

/-! The actual coinduced carrier is the kernel of its finite coordinate
equations. No model or scalar-extension comparison is assumed. -/
noncomputable section
namespace Feit.CoinducedCoordinateEquationsR13

variable {K G H I : Type*} [Field K] [Monoid G] [Monoid H]
  (φ : G →* H) (ρ : Representation K G (I → K))

def equations : ((H × I) → K) →ₗ[K] ((G × H × I) → K) where
  toFun f p := f (φ p.1 * p.2.1, p.2.2) -
    ρ p.1 (fun i => f (p.2.1, i)) p.2.2
  map_add' f g := by
    funext p
    have ha : ρ p.1 (fun i => f (p.2.1, i) + g (p.2.1, i)) p.2.2 =
        ρ p.1 (fun i => f (p.2.1, i)) p.2.2 +
          ρ p.1 (fun i => g (p.2.1, i)) p.2.2 :=
      congrFun ((ρ p.1).map_add (fun i => f (p.2.1, i))
        (fun i => g (p.2.1, i))) p.2.2
    simp only [Pi.add_apply]
    rw [ha]
    ring
  map_smul' c f := by
    funext p
    have hs : ρ p.1 (fun i => c • f (p.2.1, i)) p.2.2 =
        c • ρ p.1 (fun i => f (p.2.1, i)) p.2.2 :=
      congrFun ((ρ p.1).map_smul c (fun i => f (p.2.1, i))) p.2.2
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sub]
    rw [hs]

theorem mem_kernel_iff (f : (H × I) → K) :
    f ∈ (equations φ ρ).ker ↔
      ∀ g h i, f (φ g * h, i) = ρ g (fun j => f (h, j)) i := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hf g h i
    exact sub_eq_zero.mp (congrFun hf (g, h, i))
  · intro hf
    funext p
    exact sub_eq_zero.mpr (hf p.1 p.2.1 p.2.2)

def coindKernelEquiv : Representation.coindV φ ρ ≃ₗ[K] (equations φ ρ).ker where
  toFun f := ⟨fun p => f.val p.1 p.2, (mem_kernel_iff φ ρ _).mpr (by
    intro g h i
    exact congrFun (f.property g h) i)⟩
  invFun f := ⟨fun h i => f.val (h, i), by
    intro g h
    funext i
    exact (mem_kernel_iff φ ρ _).mp f.property g h i⟩
  left_inv f := by apply Subtype.ext; rfl
  right_inv f := by apply Subtype.ext; rfl
  map_add' f g := by apply Subtype.ext; rfl
  map_smul' c f := by apply Subtype.ext; rfl

theorem coindKernelEquiv_apply (f : Representation.coindV φ ρ) (h : H) (i : I) :
    (coindKernelEquiv φ ρ f).val (h, i) = f.val h i := rfl

theorem coindKernelEquiv_symm_apply (f : (equations φ ρ).ker) (h : H) (i : I) :
    ((coindKernelEquiv φ ρ).symm f).val h i = f.val (h, i) := rfl

end Feit.CoinducedCoordinateEquationsR13
