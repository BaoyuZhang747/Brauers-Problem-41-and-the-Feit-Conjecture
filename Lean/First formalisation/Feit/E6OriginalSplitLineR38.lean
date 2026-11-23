import Feit.E7DiagonalNormalizedCarrierLineR38

/-! The split E6 line is extended first over gamma and then over h.
Only the actual two cyclic quotients are used, and the original base is
normalized, not assumed to be centralized, by these outer elements. -/

noncomputable section
open scoped Pointwise
namespace Feit.E6OriginalSplitLineR38
open CyclicNormCarrier

variable {G : Type*} [Group G] [Finite G]

/-- The general normalizer normal form needed in the split case. -/
theorem normalizer_form (C : Subgroup G) (gamma : G)
    (hn : gamma ∈ Subgroup.normalizer (C : Set G))
    (x : carrier C gamma) : ∃ c : C, ∃ z : ℤ, (c : G) * gamma ^ z = x := by
  have hx := x.property
  change (x : G) ∈ (C ⊔ Subgroup.zpowers gamma : Subgroup G) at hx
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left C
    (Subgroup.zpowers gamma) (Subgroup.zpowers_le.mpr hn)] at hx
  obtain ⟨c, hc, t, ht, he⟩ := hx
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
  exact ⟨⟨c, hc⟩, z, he⟩

/-- Commuting with gamma preserves its extension, while h only normalizes C. -/
theorem extension_invariant (C : Subgroup G) (gamma h : G)
    (hg : gamma ∈ Subgroup.normalizer (C : Set G))
    (hh : h ∈ Subgroup.normalizer (C : Set G)) (hcomm : Commute h gamma)
    (beta : C →* ℂˣ) (beta0 : carrier C gamma →* ℂˣ)
    (hbeta0 : ∀ c : C, beta0 (Subgroup.inclusion (le_carrier C gamma) c) = beta c)
    (hinv : ∀ c : C, ∀ hc : h * (c : G) * h⁻¹ ∈ C,
      beta ⟨h * (c : G) * h⁻¹, hc⟩ = beta c) :
    h ∈ Subgroup.normalizer ((carrier C gamma : Subgroup G) : Set G) ∧
      ∀ x : carrier C gamma, ∀ hx : h * (x : G) * h⁻¹ ∈ carrier C gamma,
        beta0 ⟨h * (x : G) * h⁻¹, hx⟩ = beta0 x := by
  have hzg : h ∈ Subgroup.centralizer ((Subgroup.zpowers gamma : Subgroup G) : Set G) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro t ht
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
    exact (hcomm.zpow_right z).eq.symm
  have hn := Subgroup.normalizer_inf_normalizer_le_normalizer_sup C (Subgroup.zpowers gamma)
    ⟨hh, Subgroup.centralizer_le_normalizer _ hzg⟩
  refine ⟨hn, ?_⟩
  intro x hx
  obtain ⟨c, z, he⟩ := normalizer_form C gamma hg x
  let c' : C := ⟨h * (c : G) * h⁻¹,
    (Subgroup.mem_normalizer_iff.mp hh (c : G)).mp c.property⟩
  have hz : h⁻¹ * gamma ^ z = gamma ^ z * h⁻¹ :=
    ((hcomm.zpow_right z).inv_left).eq
  have hform : x = Subgroup.inclusion (le_carrier C gamma) c * generator C gamma ^ z :=
    Subtype.ext he.symm
  have hconj : (⟨h * (x : G) * h⁻¹, hx⟩ : carrier C gamma) =
      Subgroup.inclusion (le_carrier C gamma) c' * generator C gamma ^ z := by
    apply Subtype.ext
    change h * (x : G) * h⁻¹ = (h * (c : G) * h⁻¹) * gamma ^ z
    rw [← he]
    calc
      h * ((c : G) * gamma ^ z) * h⁻¹ = (h * (c : G)) * (gamma ^ z * h⁻¹) := by
        simp only [mul_assoc]
      _ = (h * (c : G)) * (h⁻¹ * gamma ^ z) := congrArg (fun y => (h * (c : G)) * y) hz.symm
      _ = (h * (c : G) * h⁻¹) * gamma ^ z := (mul_assoc _ _ _).symm
  rw [hconj]
  rw [hform]
  simp only [map_mul, hbeta0]
  exact congrArg (fun y => y * beta0 (generator C gamma ^ z)) (hinv c c'.property)

/-- Compose the two actual cyclic extensions without a cyclic full-quotient premise. -/
theorem split_line (D D0 C : Subgroup G) [D.Normal] [D0.Normal]
    (hDD0 : D ≤ D0) (hCD : C ≤ D) (gamma h : G) (f : ℕ)
    (hgammaD0 : gamma ∈ D0)
    (hg : gamma ∈ Subgroup.normalizer (C : Set G))
    (hh : h ∈ Subgroup.normalizer (C : Set G)) (hcomm : Commute h gamma)
    (hperiodGamma : period D gamma = 2) (hgamma2 : gamma ^ 2 = 1)
    (hperiodH : period D0 h = f) (c : C) (hpower : h ^ f = (c : G))
    (beta : C →* ℂˣ) (eta alpha : ℂˣ) (heta : eta ^ 2 = 1)
    (halpha : alpha ^ f = beta c)
    (hgammaInv : ∀ x : C, ∀ hx : gamma * (x : G) * gamma⁻¹ ∈ C,
      beta ⟨gamma * (x : G) * gamma⁻¹, hx⟩ = beta x)
    (hhInv : ∀ x : C, ∀ hx : h * (x : G) * h⁻¹ ∈ C,
      beta ⟨h * (x : G) * h⁻¹, hx⟩ = beta x) :
    carrier (carrier C gamma) h ⊓ D = C ∧
      ∃ beta0 : carrier C gamma →* ℂˣ,
        (∀ x : C, beta0 (Subgroup.inclusion (le_carrier C gamma) x) = beta x) ∧
        beta0 (generator C gamma) = eta ∧
        ∃ Y : carrier (carrier C gamma) h →* ℂˣ,
          (∀ x : carrier C gamma,
            Y (Subgroup.inclusion (le_carrier (carrier C gamma) h) x) = beta0 x) ∧
          Y (generator (carrier C gamma) h) = alpha := by
  have hpg : gamma ^ period D gamma ∈ C := by
    rw [hperiodGamma, hgamma2]
    exact C.one_mem
  have hgel : (⟨gamma ^ period D gamma, hpg⟩ : C) = 1 := by
    apply Subtype.ext
    change gamma ^ period D gamma = 1
    rw [hperiodGamma, hgamma2]
  have hvg : eta ^ period D gamma = beta ⟨gamma ^ period D gamma, hpg⟩ := by
    rw [hgel, map_one, hperiodGamma, heta]
  obtain ⟨hinter0, beta0, hbeta0, hbetaGamma⟩ :=
    E7DiagonalNormalizedCarrierLineR38.exists_line D C gamma hCD hg hpg beta eta hgammaInv hvg
  have hC0D0 : carrier C gamma ≤ D0 :=
    sup_le (hCD.trans hDD0) (Subgroup.zpowers_le.mpr hgammaD0)
  obtain ⟨hn, hinv⟩ := extension_invariant C gamma h hg hh hcomm beta beta0 hbeta0 hhInv
  have hph : h ^ period D0 h ∈ carrier C gamma := by
    rw [hperiodH, hpower]
    exact le_carrier C gamma c.property
  have hhel : (⟨h ^ period D0 h, hph⟩ : carrier C gamma) =
      Subgroup.inclusion (le_carrier C gamma) c := by
    apply Subtype.ext
    change h ^ period D0 h = (c : G)
    rw [hperiodH, hpower]
  have hvh : alpha ^ period D0 h = beta0 ⟨h ^ period D0 h, hph⟩ := by
    rw [hhel, hperiodH, halpha, hbeta0]
  obtain ⟨hinter, Y, hY, hYh⟩ := E7DiagonalNormalizedCarrierLineR38.exists_line
    D0 (carrier C gamma) h hC0D0 hn hph beta0 alpha hinv hvh
  refine ⟨?_, beta0, hbeta0, hbetaGamma, Y, hY, hYh⟩
  calc
    carrier (carrier C gamma) h ⊓ D = (carrier (carrier C gamma) h ⊓ D0) ⊓ D := by
      rw [inf_assoc, inf_eq_right.mpr hDD0]
    _ = carrier C gamma ⊓ D := by rw [hinter]
    _ = C := hinter0

end Feit.E6OriginalSplitLineR38
