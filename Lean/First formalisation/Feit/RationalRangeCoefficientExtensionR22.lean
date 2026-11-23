import Feit.RationalComponentCoefficientTransportR22

/-! The canonical coefficient realization preserves the SAME rational matrix
index. Transport a supplied extension on that literal primitive range, with
its original correction matrix and generator formula. No second splitting,
target extension, or invariant primitive range for B is supplied. -/

noncomputable section
open scoped TensorProduct
namespace Feit.RationalRangeCoefficientExtensionR22
open Representation RationalHeckeCornerR2 MatrixComponentRangeR14
open RationalMatrixBaseChangeR2 StandardMatrixProductCornerR2
open SemilinearCommutantRealizationR22

variable {G V W A ι : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Ring A] [Algebra ℚ A]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (rho : Representation ℂ G V) (tau : Representation ℂ G W) (σ : ℂ ≃+* ℂ)

local instance (γ : ℂ ≃+* ℂ) :
    RingHomInvPair γ.toRingHom γ.symm.toRingHom := RingHomInvPair.of_ringEquiv γ
local instance (γ : ℂ ≃+* ℂ) :
    RingHomInvPair γ.symm.toRingHom γ.toRingHom := RingHomInvPair.of_ringEquiv_symm γ

variable (E : V ≃ₛₗ[σ.toRingHom] W) (hE : ∀ g x, E (rho g x) = tau g (E x))
  (α : ℂ ⊗[ℚ] A ≃ₐ[ℂ] IntertwiningMap rho rho) (i : ι) (j : n i)

local notation "β" => realization rho tau σ E hE A α
local notation "P₁" => rationalImage n eA rho α i j
local notation "P₂" => rationalImage n eA tau β i j
local notation "S₁" => LinearMap.range (Representation.IntertwiningMap.toLinearMap (P₁))
local notation "S₂" => LinearMap.range (Representation.IntertwiningMap.toLinearMap (P₂))

/-- The literal image of the same rational idempotent, in both realizations. -/
def rangeEquiv : S₁ ≃ₛₗ[σ.toRingHom] S₂ := by
  have hact : ∀ x, E (P₁ x) = P₂ (E x) := by
    intro x
    change E (α (1 ⊗ₜ[ℚ] rationalIdempotent n eA i j) x) =
      β (1 ⊗ₜ[ℚ] rationalIdempotent n eA i j) (E x)
    rw [realization_tmul, map_one, E.symm_apply_apply]
  exact
    { toFun := fun x => ⟨E x.val, by
        obtain ⟨y, hy⟩ := x.property
        exact ⟨E y, (hact y).symm.trans (congrArg E hy)⟩⟩
      invFun := fun x => ⟨E.symm x.val, by
        obtain ⟨y, hy⟩ := x.property
        refine ⟨E.symm y, E.injective ?_⟩
        exact (hact (E.symm y)).trans ((congrArg (P₂) (E.apply_symm_apply y)).trans
          (hy.trans (E.apply_symm_apply x.val).symm))⟩
      left_inv := fun x => Subtype.ext (E.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (E.apply_symm_apply x.val)
      map_add' := fun x y => Subtype.ext (map_add E x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smulₛₗ E c x.val) }

local notation "e" => rangeEquiv n eA rho tau σ E hE α i j

theorem rangeEquiv_apply (x : S₁) : (e x).val = E x.val := rfl

theorem rangeEquiv_intertwines (g : G) (x : S₁) :
    e ((P₁).range.toRepresentation g x) = (P₂).range.toRepresentation g (e x) := by
  apply Subtype.ext
  change E (rho g x.val) = tau g (E x.val)
  exact hE g x.val

variable {L : Type*} [Group L]

/-- The whole target extension is constructed from the original extension. -/
def extension (R : Representation ℂ L (LinearMap.range
    (rationalImage n eA rho α i j).toLinearMap)) : Representation ℂ L S₂ :=
  (e).conjRingEquiv.toMonoidHom.comp R

theorem extension_apply (R : Representation ℂ L S₁) (a : L) (x : S₂) :
    extension n eA rho tau σ E hE α i j R a x = e (R a ((e).symm x)) := rfl

theorem extension_restrict (R : Representation ℂ L S₁) (inclusion : G →* L)
    (hR : ∀ g, R (inclusion g) = (P₁).range.toRepresentation g) (g : G) :
    extension n eA rho tau σ E hE α i j R (inclusion g) =
      (P₂).range.toRepresentation g := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change E ((R (inclusion g) ((e).symm x)).val) = tau g x.val
  have hr := congrArg (fun T : Module.End ℂ S₁ => (T ((e).symm x)).val) (hR g)
  change (R (inclusion g) ((e).symm x)).val =
    rho g (((e).symm x).val) at hr
  have hc : E (((e).symm x).val) = x.val :=
    congrArg Subtype.val ((e).apply_symm_apply x)
  exact (congrArg E hr).trans ((hE g _).trans (congrArg (tau g) hc))

/-- No inverse matrix preimage is needed for the actual corrected generator. -/
theorem extension_generator (R : Representation ℂ L S₁) (generator : L)
    (B : (Matrix (n i) (n i) ℂ)ˣ) (b₀ : Matrix (n i) (n i) ℚ)
    (hB : B.val = b₀.map (algebraMap ℚ ℂ))
    (Q₁ : Module.End ℂ V) (Q₂ : Module.End ℂ W)
    (hQ : ∀ x, E (Q₁ x) = Q₂ (E x))
    (hgen : ∀ x : S₁, (R generator x).val =
      Q₁ (component n rho (matrixDecomposition n eA rho α) i B.inv x.val)) (y : S₂) :
    (extension n eA rho tau σ E hE α i j R generator y).val =
      Q₂ (component n tau (matrixDecomposition n eA tau β) i B.inv y.val) := by
  change E ((R generator ((e).symm y)).val) = _
  rw [hgen]
  have h := RationalComponentCoefficientTransportR22.corrected_transport
    n eA rho tau σ E hE α i B b₀ hB Q₁ Q₂ hQ (((e).symm y).val)
  have hc : E (((e).symm y).val) = y.val :=
    congrArg Subtype.val ((e).apply_symm_apply y)
  exact h.trans (congrArg
    (fun x => Q₂ (component n tau (matrixDecomposition n eA tau β) i B.inv x)) hc)

end Feit.RationalRangeCoefficientExtensionR22
