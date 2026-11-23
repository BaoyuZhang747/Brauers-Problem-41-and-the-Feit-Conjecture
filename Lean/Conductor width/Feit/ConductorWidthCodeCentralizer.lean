import Feit.ConductorWidthCodeProduct
import Feit.ConductorWidthProductCentralizer
import Feit.ConductorWidthPrimitiveFaithful

/-! # The actual code group's normal-base centralizer and faithful extension -/

namespace Feit.ConductorWidth.CodeProduct

universe u
variable {n : ℕ} (A : Fin n → Type u) [∀ i, Group (A i)]
  (π : ∀ i, A i →* Multiplicative (ZMod 2))
  (B : Submodule (ZMod 2) (Fin n → ZMod 2))

theorem normalMap_centralizer_eq_bot
    (hc : ∀ i, Subgroup.centralizer ((π i).ker : Set (A i)) = ⊥) :
    Subgroup.centralizer ((normalMap A π B).range : Set (codeSubgroup A π B)) = ⊥ :=
  centralizer_range_product_inclusion_eq_bot A (fun i => (π i).ker)
    (codeSubgroup A π B) (normalMap A π B) (fun _ _ => rfl) hc

theorem injective_of_normalMap {M : Type*} [Monoid M]
    (f : codeSubgroup A π B →* M)
    (hf : Function.Injective (f.comp (normalMap A π B)))
    (hc : ∀ i, Subgroup.centralizer ((π i).ker : Set (A i)) = ⊥) :
    Function.Injective f := by
  let N := (normalMap A π B).range
  letI : N.Normal := by
    dsimp only [N]
    rw [normalMap_range]
    infer_instance
  apply injective_of_normal_restriction_of_centralizer N f ?_
    (normalMap_centralizer_eq_bot A π B hc)
  intro x y hxy
  obtain ⟨a, ha⟩ := x.property
  obtain ⟨b, hb⟩ := y.property
  have hab : a = b := hf (by
    change f (normalMap A π B a) = f (normalMap A π B b)
    rw [ha, hb]
    exact hxy)
  apply Subtype.ext
  exact ha.symm.trans ((congrArg (normalMap A π B) hab).trans hb)

theorem semidirect_normalMap_centralizer_eq_bot
    (S : Fin n → Type u) [∀ i, Group (S i)]
    (φ : ∀ i, Multiplicative (ZMod 2) →* MulAut (S i))
    (hc : ∀ i, Subgroup.center (S i) = ⊥)
    (ho : ∀ i, φ i (Multiplicative.ofAdd 1) ∉
      (MulAut.conj : S i →* MulAut (S i)).range) :
    Subgroup.centralizer
      ((normalMap (fun i => S i ⋊[φ i] Multiplicative (ZMod 2))
        (fun _ => SemidirectProduct.rightHom) B).range :
        Set (codeSubgroup (fun i => S i ⋊[φ i] Multiplicative (ZMod 2))
          (fun _ => SemidirectProduct.rightHom) B)) = ⊥ := by
  apply normalMap_centralizer_eq_bot
  intro i
  rw [← SemidirectProduct.range_inl_eq_ker_rightHom]
  exact centralizer_binary_semidirect_eq_bot (φ i) (hc i) (ho i)

end Feit.ConductorWidth.CodeProduct
