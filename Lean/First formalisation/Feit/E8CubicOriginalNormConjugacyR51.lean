import Feit.E8CubicOriginalTorusLangNormR51
import Feit.IrrGaloisActions

/-! Equal norms give conjugacy in the SAME ambient group through the
actual fixed torus inclusion. Only the finite fixed subgroup is embedded;
the full algebraic torus is not incorrectly mapped into a finite group. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalNormConjugacyR51
open LangNormCarrier E8CubicOriginalTorusLangNormR51

theorem original_torus_coset_conjugacy
    {T A : Type*} [CommGroup T] [Group A]
    (F : T →* T) (r : ℕ) (C : Subgroup T)
    (hC : ∀ a : T, a ∈ C ↔ F^[r] a = a)
    (FC : C →* C) (hFC : ∀ a : C, (FC a : T) = F a)
    (i : C →* A) (phi : A)
    (hphi : ∀ a : C, phi * i a * phi⁻¹ = i (FC a))
    (hLang : Function.Surjective (lift F)) (x y : C)
    (hnorm : twistedProduct F (x : T) r = twistedProduct F (y : T) r) :
    ∃ a : C, i a * (i x * phi) * (i a)⁻¹ = i y * phi := by
  obtain ⟨a, ha, he⟩ :=
    (equal_norm_iff_fixed_twisted_conjugate F r hLang (x : T) (y : T)).mp hnorm
  let ac : C := ⟨a, (hC a).mpr ha⟩
  have hey : y = ac * x * (FC ac)⁻¹ := by
    apply Subtype.ext
    change (y : T) = a * (x : T) * ((FC ac : C) : T)⁻¹
    rw [hFC]
    exact he
  have hi : phi * (i ac)⁻¹ = (i (FC ac))⁻¹ * phi := by
    have hinv := congrArg Inv.inv (hphi ac)
    simp only [mul_inv_rev, inv_inv] at hinv
    rw [← mul_assoc] at hinv
    calc
      phi * (i ac)⁻¹ = (phi * (i ac)⁻¹ * phi⁻¹) * phi := by group
      _ = (i (FC ac))⁻¹ * phi := by rw [hinv]
  refine ⟨ac, ?_⟩
  rw [hey, map_mul, map_mul, map_inv]
  calc
    i ac * (i x * phi) * (i ac)⁻¹ = i ac * i x * (phi * (i ac)⁻¹) := by group
    _ = i ac * i x * ((i (FC ac))⁻¹ * phi) := by rw [hi]
    _ = i ac * i x * (i (FC ac))⁻¹ * phi := by group

theorem original_torus_coset_character_eq
    {T A : Type*} [CommGroup T] [Group A] [Finite A]
    (F : T →* T) (r : ℕ) (C : Subgroup T)
    (hC : ∀ a : T, a ∈ C ↔ F^[r] a = a)
    (FC : C →* C) (hFC : ∀ a : C, (FC a : T) = F a)
    (i : C →* A) (phi : A)
    (hphi : ∀ a : C, phi * i a * phi⁻¹ = i (FC a))
    (hLang : Function.Surjective (lift F)) (x y : C)
    (hnorm : twistedProduct F (x : T) r = twistedProduct F (y : T) r)
    (X : Irr A) : X.closureValue (i x * phi) = X.closureValue (i y * phi) := by
  obtain ⟨a, ha⟩ := original_torus_coset_conjugacy F r C hC FC hFC i phi hphi hLang x y hnorm
  apply Subtype.ext
  simp only [Irr.closureValue_coe]
  rw [← ha, X.apply_conj]

end Feit.E8CubicOriginalNormConjugacyR51
