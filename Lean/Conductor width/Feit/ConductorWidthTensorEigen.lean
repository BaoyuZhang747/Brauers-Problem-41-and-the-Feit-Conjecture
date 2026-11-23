import Feit.ConductorWidthPrimeEigen
import Feit.FiniteTensorDecomposition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Nat.GCD.BigOperators

/-! # Eigenlines of the actual finite external tensor representation -/

noncomputable section
namespace Feit.ConductorWidth

open scoped TensorProduct BigOperators Function
open ConjectureE

section Transport
variable {G H V W : Type*} [Group G] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem hasScalar_of_equiv {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) {g : G} {z : ℂ} (h : HasScalar ρ g z) : HasScalar σ g z := by
  obtain ⟨v, hv, he⟩ := h
  refine ⟨e v, (map_ne_zero_iff e e.injective).mpr hv, ?_⟩
  change σ g (e.toIntertwiningMap v) = z • e.toIntertwiningMap v
  rw [← e.toIntertwiningMap.isIntertwining, he, map_smul]

theorem externalTensor_hasScalar (ρ : Representation ℂ G V) (σ : Representation ℂ H W)
    {g : G} {h : H} {z w : ℂ} (hz : HasScalar ρ g z) (hw : HasScalar σ h w) :
    HasScalar (Feit.externalTensor ρ σ) (g, h) (z * w) := by
  obtain ⟨v, hv, hz⟩ := hz
  obtain ⟨u, hu, hw⟩ := hw
  have hnonzero : v ⊗ₜ[ℂ] u ≠ 0 := by
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv
    intro he
    have h := congrArg (fun t => TensorProduct.lid ℂ W (TensorProduct.map f LinearMap.id t)) he
    exact hu (by simpa [hf] using h)
  refine ⟨v ⊗ₜ[ℂ] u, hnonzero, ?_⟩
  rw [Feit.externalTensor_tmul, hz, hw, TensorProduct.smul_tmul_smul]

variable [Finite G] [Finite H]

theorem ordinary_externalTensor_hasScalar (χ : OrdinaryIrreducibleCharacter G)
    (ψ : OrdinaryIrreducibleCharacter H) {g : G} {h : H} {z w : ℂ}
    (hz : HasScalar χ.representation g z) (hw : HasScalar ψ.representation h w) :
    HasScalar (χ.externalTensor ψ).representation (g, h) (z * w) :=
  hasScalar_of_equiv (coordinateRepresentationEquiv (Feit.externalTensor χ.representation ψ.representation))
    (externalTensor_hasScalar χ.representation ψ.representation hz hw)

end Transport

universe u

theorem finExternalTensor_hasScalar :
    ∀ (n : ℕ) (G : Fin n → Type u) [∀ i, Group (G i)] [∀ i, Finite (G i)]
      (χ : ∀ i, OrdinaryIrreducibleCharacter (G i)) (g : ∀ i, G i) (z : Fin n → ℂ),
      (∀ i, HasScalar (χ i).representation (g i) (z i)) →
      HasScalar (finExternalTensor n G χ).representation g (∏ i, z i) := by
  intro n
  induction n with
  | zero =>
    intro G _ _ χ g z _
    change ∃ v : Fin 1 → ℂ, v ≠ 0 ∧
      linearCharacterRepresentation (1 : (∀ i, G i) →* ℂˣ) g v = (∏ i, z i) • v
    refine ⟨1, one_ne_zero, ?_⟩
    simp [linearCharacterRepresentation]
  | succ n ih =>
    intro G _ _ χ g z hz
    have h := ordinary_externalTensor_hasScalar (χ 0)
      (finExternalTensor n (fun i => G i.succ) (fun i => χ i.succ)) (hz 0)
      (ih (fun i => G i.succ) (fun i => χ i.succ) (fun i => g i.succ)
        (fun i => z i.succ) (fun i => hz i.succ))
    change HasScalar ((χ 0).externalTensor
      (finExternalTensor n (fun i => G i.succ) (fun i => χ i.succ))).representation
      (g 0, fun i => g i.succ) (∏ i, z i)
    simpa only [Fin.prod_univ_succ] using h

theorem orderOf_product_coprime : ∀ (n : ℕ) (z : Fin n → ℂ) (p : Fin n → ℕ),
    (∀ i, orderOf (z i) = p i) → Pairwise (Nat.Coprime on p) →
      orderOf (∏ i, z i) = ∏ i, p i := by
  intro n
  induction n with
  | zero => intro z p _ _; simp
  | succ n ih =>
    intro z p hz hp
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have ht := ih (fun i => z i.succ) (fun i => p i.succ)
      (fun i => hz i.succ) (fun i j hij => hp (fun he => hij (Fin.succ_inj.mp he)))
    have hc : (orderOf (z 0)).Coprime (orderOf (∏ i : Fin n, z i.succ)) := by
      rw [hz, ht]
      exact Nat.coprime_prod_right_iff.mpr fun i _ => hp (Fin.succ_ne_zero i).symm
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (Commute.all _ _) hc, hz, ht]

theorem orderOf_finProduct_coprime :
    ∀ (n : ℕ) (G : Fin n → Type u) [∀ i, Group (G i)]
      (g : ∀ i, G i) (p : Fin n → ℕ),
      (∀ i, orderOf (g i) = p i) → Pairwise (Nat.Coprime on p) →
        orderOf g = ∏ i, p i := by
  intro n
  induction n with
  | zero =>
    intro G _ g p _ _
    have hg : g = 1 := Subsingleton.elim _ _
    simp [hg]
  | succ n ih =>
    intro G _ g p hg hp
    rw [← (finProductSplit G).orderOf_eq g, Prod.orderOf]
    change (orderOf (g 0)).lcm (orderOf (fun i : Fin n => g i.succ)) = _
    rw [hg 0, ih (fun i => G i.succ) (fun i => g i.succ) (fun i => p i.succ)
      (fun i => hg i.succ) (fun i j hij => hp (fun he => hij (Fin.succ_inj.mp he))), Fin.prod_univ_succ]
    exact Nat.Coprime.lcm_eq_mul (Nat.coprime_prod_right_iff.mpr fun i _ => hp (Fin.succ_ne_zero i).symm)

end Feit.ConductorWidth
