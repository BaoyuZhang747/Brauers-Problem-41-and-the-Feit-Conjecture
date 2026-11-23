import Feit.RadicalAverageTranslationR14
import Feit.CoinducedRadicalFieldR13

/-! The literal representative translation and full Carter average on the
original induced-function carriers. The transported source representation is
constructed from subgroup conjugation; landing and right equivariance are
proved from the actual Levi/radical data, without a gallery law. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CoinducedCarterTranslationR14
open RadicalAverageTranslationR14 RadicalAverageProductCompositionR14
open RadicalSemilinearReturnR13

variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

def conjugateRepresentation (n : G) (P : Subgroup G)
    (ρ : Representation K P V) :
    Representation K (P.map (MulAut.conj n).toMonoidHom) V :=
  ρ.comp ((MulAut.conj n).subgroupMap P).symm.toMonoidHom

theorem translate_mem (n : G) (P : Subgroup G) (ρ : Representation K P V)
    (f : Representation.coindV P.subtype ρ) :
    translate (K := K) n f.val ∈
      Representation.coindV (P.map (MulAut.conj n).toMonoidHom).subtype
        (conjugateRepresentation n P ρ) := by
  intro q x
  let e := (MulAut.conj n).subgroupMap P
  obtain ⟨p, rfl⟩ := e.surjective q
  change f.val (n⁻¹ * ((e p : G) * x)) =
    ρ (e.symm (e p)) (f.val (n⁻¹ * x))
  rw [e.symm_apply_apply]
  have hx : n⁻¹ * ((e p : G) * x) = (p : G) * (n⁻¹ * x) := by
    change n⁻¹ * ((n * (p : G) * n⁻¹) * x) = _
    group
  rw [hx]
  exact f.property p (n⁻¹ * x)

def translation (n : G) (P : Subgroup G) (ρ : Representation K P V) :
    (Representation.coind P.subtype ρ).IntertwiningMap
      (Representation.coind (P.map (MulAut.conj n).toMonoidHom).subtype
        (conjugateRepresentation n P ρ)) where
  toLinearMap := ((translate (K := K) n).comp
    (Representation.coindV P.subtype ρ).subtype).codRestrict _ (translate_mem n P ρ)
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change f.val ((n⁻¹ * x) * g) = f.val (n⁻¹ * (x * g))
    rw [mul_assoc]

theorem translation_apply (n : G) (P : Subgroup G) (ρ : Representation K P V)
    (f : Representation.coindV P.subtype ρ) (x : G) :
    (translation n P ρ f).val x = f.val (n⁻¹ * x) := rfl

section Average
variable (n : G) (P Q L W : Subgroup G)
  (ρP : Representation K P V) (ρQ : Representation K Q V)
  (hLP : L ≤ P.map (MulAut.conj n).toMonoidHom) (hLQ : L ≤ Q) (hWQ : W ≤ Q)
  (hnorm : L ≤ Subgroup.normalizer (W : Set G))
  (hfactor : ∀ q : Q, ∃ l : L, ∃ w : W, (q : G) = (l : G) * (w : G))
  (hcommon : ∀ l : L, conjugateRepresentation n P ρP (Subgroup.inclusion hLP l) =
    ρQ (Subgroup.inclusion hLQ l))
  (hkernel : ∀ w : W, ρQ (Subgroup.inclusion hWQ w) = 1)

include hLP hLQ hWQ hnorm hfactor hcommon hkernel in
theorem theta_mem (f : Representation.coindV P.subtype ρP) :
    theta (K := K) W n f.val ∈ Representation.coindV Q.subtype ρQ := by
  have h := CoinducedRadicalFieldR13.sum_mem_coind
    (P.map (MulAut.conj n).toMonoidHom) Q L W
    (conjugateRepresentation n P ρP) ρQ hLP hLQ hWQ hnorm hfactor hcommon hkernel
    (translation n P ρP f)
  exact (Representation.coindV Q.subtype ρQ).smul_mem (Nat.card W : K)⁻¹ h

def thetaMap : (Representation.coind P.subtype ρP).IntertwiningMap
    (Representation.coind Q.subtype ρQ) where
  toLinearMap := ((theta (K := K) W n).comp
    (Representation.coindV P.subtype ρP).subtype).codRestrict _
      (theta_mem n P Q L W ρP ρQ hLP hLQ hWQ hnorm hfactor hcommon hkernel)
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change (Nat.card W : K)⁻¹ • (∑ w : W, f.val ((n⁻¹ * ((w : G)⁻¹ * x)) * g)) =
      (Nat.card W : K)⁻¹ • ∑ w : W, f.val (n⁻¹ * ((w : G)⁻¹ * (x * g)))
    simp only [mul_assoc]

theorem thetaMap_apply (f : Representation.coindV P.subtype ρP) (x : G) :
    (thetaMap n P Q L W ρP ρQ hLP hLQ hWQ hnorm hfactor hcommon hkernel f).val x =
      (Nat.card W : K)⁻¹ • ∑ w : W, f.val (n⁻¹ * (w : G) * x) :=
  theta_apply (K := K) W n f.val x
end Average
end Feit.CoinducedCarterTranslationR14
