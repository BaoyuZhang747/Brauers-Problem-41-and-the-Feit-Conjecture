import Feit.CenteredScalarCentralizerPairR6

/-!
The actual U2 intersection in C_U1(z) and its actual SL image are equivalent.
The equivalence preserves the original theta and the same ambient product z*u.
This identifies the two literal averages; no character value is supplied.
-/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.CenteredScalarCentralizerSLImageR6
open CenteredJordanSumR2 CenteredLinearScalarElementR5
open CenteredLinearScalarCentralizerR5 CenteredScalarCentralizerPairR6
open CenteredLinearEmbeddedPairR3 EmbeddedHeisenbergInductionR3

variable (K : Type) [Field K] [Finite K] {S : Type} [Fintype S] [DecidableEq S]
  (lengths : S → ℕ) (s₀ : S) (x : Kˣ) (hx : x ^ lengths s₀ = 1)

abbrev ImageCentralizer := CoprimeWeightedCosetAverageR3.centralizer
  (normalImage K lengths) (normalizerElement K lengths s₀ x hx)

theorem image_mem (n : centralizerNormal K lengths s₀ x) :
    ambientEquiv (inclusion K lengths) (inclusion_injective K lengths)
      (CenteredUnipotentHeisenbergR2.normal K lengths) (normalInclusion K lengths s₀ x n) ∈
        ImageCentralizer K lengths s₀ x hx := by
  apply (CoprimeWeightedCosetAverageR3.mem_centralizer_iff _ _ _).mpr
  change special K lengths s₀ x hx * inclusion K lengths n.val.val =
    inclusion K lengths n.val.val * special K lengths s₀ x hx
  apply Matrix.SpecialLinearGroup.toGL_injective
  simp only [map_mul, toGL_special, toGL_inclusion]
  apply Units.ext
  exact (mem_centralizer_iff K lengths s₀ x 1 zero_lt_one n.val.val).mp n.val.property

def normalImageHom : centralizerNormal K lengths s₀ x →* ImageCentralizer K lengths s₀ x hx where
  toFun n := ⟨ambientEquiv (inclusion K lengths) (inclusion_injective K lengths)
    (CenteredUnipotentHeisenbergR2.normal K lengths) (normalInclusion K lengths s₀ x n),
      image_mem K lengths s₀ x hx n⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' n m := by apply Subtype.ext; simp

theorem normalImageHom_injective : Function.Injective (normalImageHom K lengths s₀ x hx) := by
  intro n m h
  have he := (ambientEquiv (inclusion K lengths) (inclusion_injective K lengths)
    (CenteredUnipotentHeisenbergR2.normal K lengths)).injective (congrArg Subtype.val h)
  have he' : n.val.val = m.val.val :=
    congrArg (fun u : CenteredUnipotentHeisenbergR2.normal K lengths => u.val) he
  exact Subtype.ext (Subtype.ext he')

theorem normalImageHom_surjective : Function.Surjective (normalImageHom K lengths s₀ x hx) := by
  rintro ⟨v, hv⟩
  let n := (ambientEquiv (inclusion K lengths) (inclusion_injective K lengths)
    (CenteredUnipotentHeisenbergR2.normal K lengths)).symm v
  have hnval : inclusion K lengths n.val = v.val := by
    exact congrArg Subtype.val ((ambientEquiv (inclusion K lengths) (inclusion_injective K lengths)
      (CenteredUnipotentHeisenbergR2.normal K lengths)).apply_symm_apply v)
  have hn : n.val ∈ centralizer K lengths s₀ x 1 zero_lt_one := by
    apply (mem_centralizer_iff K lengths s₀ x 1 zero_lt_one n.val).mpr
    have hc := (CoprimeWeightedCosetAverageR3.mem_centralizer_iff _ _ v).mp hv
    change special K lengths s₀ x hx * v.val = v.val * special K lengths s₀ x hx at hc
    rw [← hnval] at hc
    have hg := congrArg Matrix.SpecialLinearGroup.toGL hc
    simp only [map_mul, toGL_special, toGL_inclusion] at hg
    exact congrArg Units.val hg
  refine ⟨⟨⟨n.val, hn⟩, n.property⟩, ?_⟩
  apply Subtype.ext
  exact (ambientEquiv (inclusion K lengths) (inclusion_injective K lengths)
    (CenteredUnipotentHeisenbergR2.normal K lengths)).apply_symm_apply v

def normalImageEquiv : centralizerNormal K lengths s₀ x ≃* ImageCentralizer K lengths s₀ x hx :=
  MulEquiv.ofBijective (normalImageHom K lengths s₀ x hx)
    ⟨normalImageHom_injective K lengths s₀ x hx, normalImageHom_surjective K lengths s₀ x hx⟩

@[simp] theorem normalImageEquiv_toGL (n : centralizerNormal K lengths s₀ x) :
    Matrix.SpecialLinearGroup.toGL (normalImageEquiv K lengths s₀ x hx n).val.val =
      n.val.val.val := toGL_inclusion K lengths n.val.val

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

@[simp] theorem normalImageEquiv_theta (n : centralizerNormal K lengths s₀ x) :
    normalCharacter K lengths p (normalImageEquiv K lengths s₀ x hx n).val =
      centralizerTheta K lengths s₀ p x n :=
  ambientTheta_original (inclusion K lengths) (inclusion_injective K lengths)
    (CenteredUnipotentHeisenbergR2.normal K lengths) (CenteredUnipotentHeisenbergR2.theta K lengths p)
    (normalInclusion K lengths s₀ x n)

local instance : Fintype (centralizerNormal K lengths s₀ x) := Fintype.ofFinite _
local instance : Fintype (ImageCentralizer K lengths s₀ x hx) := Fintype.ofFinite _

theorem normal_sum (f : (Matrix (Index lengths) (Index lengths) K)ˣ → ℂ) :
    ∑ n : centralizerNormal K lengths s₀ x, (centralizerTheta K lengths s₀ p x n⁻¹ : ℂ) *
      f (scalarHom K lengths s₀ x * n.val.val.val) =
    ∑ v : ImageCentralizer K lengths s₀ x hx, (normalCharacter K lengths p v.val⁻¹ : ℂ) *
      f (Matrix.SpecialLinearGroup.toGL (special K lengths s₀ x hx * v.val.val)) := by
  refine Fintype.sum_equiv (normalImageEquiv K lengths s₀ x hx).toEquiv _ _ ?_
  intro n
  have ht : normalCharacter K lengths p (normalImageEquiv K lengths s₀ x hx n).val⁻¹ =
      centralizerTheta K lengths s₀ p x n⁻¹ := by
    rw [map_inv, map_inv, normalImageEquiv_theta]
  change (centralizerTheta K lengths s₀ p x n⁻¹ : ℂ) *
      f (scalarHom K lengths s₀ x * n.val.val.val) =
    (normalCharacter K lengths p (normalImageEquiv K lengths s₀ x hx n).val⁻¹ : ℂ) *
      f (Matrix.SpecialLinearGroup.toGL
        (special K lengths s₀ x hx * (normalImageEquiv K lengths s₀ x hx n).val.val))
  rw [ht, map_mul, toGL_special, normalImageEquiv_toGL]

theorem normalized_average (f : (Matrix (Index lengths) (Index lengths) K)ˣ → ℂ) :
    (Nat.card (centralizerNormal K lengths s₀ x) : ℂ)⁻¹ *
      ∑ n : centralizerNormal K lengths s₀ x, (centralizerTheta K lengths s₀ p x n⁻¹ : ℂ) *
        f (scalarHom K lengths s₀ x * n.val.val.val) =
    (Nat.card (ImageCentralizer K lengths s₀ x hx) : ℂ)⁻¹ *
      ∑ v : ImageCentralizer K lengths s₀ x hx, (normalCharacter K lengths p v.val⁻¹ : ℂ) *
        f (Matrix.SpecialLinearGroup.toGL (special K lengths s₀ x hx * v.val.val)) := by
  rw [normal_sum K lengths s₀ x hx p f,
    Nat.card_congr (normalImageEquiv K lengths s₀ x hx).toEquiv]

end Feit.CenteredScalarCentralizerSLImageR6
