import Feit.CenteredUnitaryScalarPairR6
import Feit.CenteredUnitaryUnipotentGenerationR3

/-!
The literal unitary U2 intersection in C_U1(z) is equivalent to its actual SU
normal-image centralizer. The same theta and the same product z*u are preserved,
so the exact finite weighted averages agree. No character value is assumed.
-/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.CenteredUnitaryScalarSUImageR6
open CenteredUnitaryScalarElementR5 CenteredUnitaryScalarPairR6
open CenteredUnitaryScalarCentralizerR3 CenteredUnitaryTransvectionsR3
open CenteredUnitaryNoncentralR3 CenteredUnitaryUnipotentGenerationR3
open EmbeddedHeisenbergInductionR3 CenteredUnitaryFiltrationR2

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hp : ∀ s, 0 < lengths s) (x : normOneUnits F K hquad) (hx : x ^ lengths s₀ = 1)

abbrev ImageCentralizer := CoprimeWeightedCosetAverageR3.centralizer
  (normalImage F K hquad lengths) (normalizerElement F K hquad lengths s₀ hp x hx)

theorem image_mem (n : centralizerNormal F K hquad lengths s₀ x) :
    ambientEquiv (inclusion F K hquad lengths)
      (toSpecialUnitary_injective F K hquad lengths 1 zero_lt_one)
      (CenteredUnitaryThetaRadicalR3.normal F K hquad lengths)
      (normalInclusion F K hquad lengths s₀ x n) ∈
        ImageCentralizer F K hquad lengths s₀ hp x hx := by
  apply (CoprimeWeightedCosetAverageR3.mem_centralizer_iff _ _ _).mpr
  change special F K hquad lengths s₀ hp x hx * inclusion F K hquad lengths n.val.val =
    inclusion F K hquad lengths n.val.val * special F K hquad lengths s₀ hp x hx
  apply Subtype.ext
  exact (Subgroup.mem_centralizer_singleton_iff.mp n.val.property).symm

def normalImageHom : centralizerNormal F K hquad lengths s₀ x →*
    ImageCentralizer F K hquad lengths s₀ hp x hx where
  toFun n := ⟨ambientEquiv (inclusion F K hquad lengths)
    (toSpecialUnitary_injective F K hquad lengths 1 zero_lt_one)
    (CenteredUnitaryThetaRadicalR3.normal F K hquad lengths)
    (normalInclusion F K hquad lengths s₀ x n), image_mem F K hquad lengths s₀ hp x hx n⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' n m := by apply Subtype.ext; simp

theorem normalImageHom_injective :
    Function.Injective (normalImageHom F K hquad lengths s₀ hp x hx) := by
  intro n m h
  have he := (ambientEquiv (inclusion F K hquad lengths)
    (toSpecialUnitary_injective F K hquad lengths 1 zero_lt_one)
    (CenteredUnitaryThetaRadicalR3.normal F K hquad lengths)).injective (congrArg Subtype.val h)
  have he' : n.val.val = m.val.val :=
    congrArg (fun u : CenteredUnitaryThetaRadicalR3.normal F K hquad lengths => u.val) he
  exact Subtype.ext (Subtype.ext he')

theorem normalImageHom_surjective :
    Function.Surjective (normalImageHom F K hquad lengths s₀ hp x hx) := by
  rintro ⟨v, hv⟩
  let n := (ambientEquiv (inclusion F K hquad lengths)
    (toSpecialUnitary_injective F K hquad lengths 1 zero_lt_one)
    (CenteredUnitaryThetaRadicalR3.normal F K hquad lengths)).symm v
  have hnval : inclusion F K hquad lengths n.val = v.val := by
    exact congrArg Subtype.val ((ambientEquiv (inclusion F K hquad lengths)
      (toSpecialUnitary_injective F K hquad lengths 1 zero_lt_one)
      (CenteredUnitaryThetaRadicalR3.normal F K hquad lengths)).apply_symm_apply v)
  have hn : n.val ∈ CenteredUnitaryScalarCentralizerR6.centralizer F K hquad lengths s₀ x
      1 zero_lt_one := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have hc := (CoprimeWeightedCosetAverageR3.mem_centralizer_iff _ _ v).mp hv
    change special F K hquad lengths s₀ hp x hx * v.val =
      v.val * special F K hquad lengths s₀ hp x hx at hc
    rw [← hnval] at hc
    exact (congrArg Subtype.val hc).symm
  refine ⟨⟨⟨n.val, hn⟩, n.property⟩, ?_⟩
  apply Subtype.ext
  exact (ambientEquiv (inclusion F K hquad lengths)
    (toSpecialUnitary_injective F K hquad lengths 1 zero_lt_one)
    (CenteredUnitaryThetaRadicalR3.normal F K hquad lengths)).apply_symm_apply v

def normalImageEquiv : centralizerNormal F K hquad lengths s₀ x ≃*
    ImageCentralizer F K hquad lengths s₀ hp x hx :=
  MulEquiv.ofBijective (normalImageHom F K hquad lengths s₀ hp x hx)
    ⟨normalImageHom_injective F K hquad lengths s₀ hp x hx,
      normalImageHom_surjective F K hquad lengths s₀ hp x hx⟩

@[simp] theorem normalImageEquiv_val (n : centralizerNormal F K hquad lengths s₀ x) :
    (normalImageEquiv F K hquad lengths s₀ hp x hx n).val.val =
      inclusion F K hquad lengths n.val.val := rfl

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

@[simp] theorem normalImageEquiv_theta (n : centralizerNormal F K hquad lengths s₀ x) :
    normalCharacter F K hquad lengths p (normalImageEquiv F K hquad lengths s₀ hp x hx n).val =
      centralizerTheta F K hquad lengths s₀ p x n :=
  ambientTheta_original (inclusion F K hquad lengths)
    (toSpecialUnitary_injective F K hquad lengths 1 zero_lt_one)
    (CenteredUnitaryThetaRadicalR3.normal F K hquad lengths)
    (CenteredUnitaryThetaRadicalR3.theta F K hquad lengths p)
    (normalInclusion F K hquad lengths s₀ x n)

local instance : Finite (specialUnitarySubgroup F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance : Finite (centralizerNormal F K hquad lengths s₀ x) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance : Fintype (centralizerNormal F K hquad lengths s₀ x) := Fintype.ofFinite _
local instance : Fintype (ImageCentralizer F K hquad lengths s₀ hp x hx) := Fintype.ofFinite _

theorem normal_sum (f : unitarySubgroup F K hquad lengths → ℂ) :
    ∑ n : centralizerNormal F K hquad lengths s₀ x, (centralizerTheta F K hquad lengths s₀ p x n⁻¹ : ℂ) *
      f (specialUnitaryInclusion F K hquad lengths
        (special F K hquad lengths s₀ hp x hx * inclusion F K hquad lengths n.val.val)) =
    ∑ v : ImageCentralizer F K hquad lengths s₀ hp x hx, (normalCharacter F K hquad lengths p v.val⁻¹ : ℂ) *
      f (specialUnitaryInclusion F K hquad lengths (special F K hquad lengths s₀ hp x hx * v.val.val)) := by
  refine Fintype.sum_equiv (normalImageEquiv F K hquad lengths s₀ hp x hx).toEquiv _ _ ?_
  intro n
  have ht : normalCharacter F K hquad lengths p (normalImageEquiv F K hquad lengths s₀ hp x hx n).val⁻¹ =
      centralizerTheta F K hquad lengths s₀ p x n⁻¹ := by
    rw [map_inv, map_inv, normalImageEquiv_theta]
  change (centralizerTheta F K hquad lengths s₀ p x n⁻¹ : ℂ) *
      f (specialUnitaryInclusion F K hquad lengths
        (special F K hquad lengths s₀ hp x hx * inclusion F K hquad lengths n.val.val)) =
    (normalCharacter F K hquad lengths p (normalImageEquiv F K hquad lengths s₀ hp x hx n).val⁻¹ : ℂ) *
      f (specialUnitaryInclusion F K hquad lengths
        (special F K hquad lengths s₀ hp x hx * (normalImageEquiv F K hquad lengths s₀ hp x hx n).val.val))
  rw [ht, normalImageEquiv_val]

theorem normalized_average (f : unitarySubgroup F K hquad lengths → ℂ) :
    (Nat.card (centralizerNormal F K hquad lengths s₀ x) : ℂ)⁻¹ *
      ∑ n : centralizerNormal F K hquad lengths s₀ x, (centralizerTheta F K hquad lengths s₀ p x n⁻¹ : ℂ) *
        f (specialUnitaryInclusion F K hquad lengths
          (special F K hquad lengths s₀ hp x hx * inclusion F K hquad lengths n.val.val)) =
    (Nat.card (ImageCentralizer F K hquad lengths s₀ hp x hx) : ℂ)⁻¹ *
      ∑ v : ImageCentralizer F K hquad lengths s₀ hp x hx, (normalCharacter F K hquad lengths p v.val⁻¹ : ℂ) *
        f (specialUnitaryInclusion F K hquad lengths (special F K hquad lengths s₀ hp x hx * v.val.val)) := by
  rw [normal_sum F K hquad lengths s₀ hp x hx p f,
    Nat.card_congr (normalImageEquiv F K hquad lengths s₀ hp x hx).toEquiv]

end Feit.CenteredUnitaryScalarSUImageR6
