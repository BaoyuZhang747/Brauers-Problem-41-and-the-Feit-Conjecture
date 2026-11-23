import Feit.OddDOriginalRationalPowerR57
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! The original component-defect/Lang argument at equal-cusps441-477.
Here p is the ACTUAL component quotient of the centralizer of the SAME s,
and p.ker is its connected centralizer. Positive Lang is used only on that
kernel. The two component-defect equations are not replaced by stronger
equations of the orthogonal representatives. The returned correction is
explicitly on the LEFT: h=c*g0, with c^-1*F(c)=defect^-1.
The actual algebraic group, component map and connected Lang interpretation
remain precise original applicability inputs. No torus-normalizer membership
of the corrected h or canonical Jordan transport is asserted. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalLangRationalPowerR57

private theorem inverter_defect_mem
    {D : Type*} [Group D] (F : D →* D) (s r : D)
    (hFs : F s = s) (hr : r * s * r⁻¹ = s⁻¹) :
    F r * r⁻¹ ∈ Subgroup.centralizer ({s} : Set D) := by
  have hFr : F r * s * (F r)⁻¹ = s⁻¹ := by
    simpa only [map_mul, map_inv, hFs] using congrArg F hr
  have hri : r * s⁻¹ * r⁻¹ = s := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg (fun x : D => x⁻¹) hr
  have hr' : r⁻¹ * s * r = s⁻¹ := by
    calc
      r⁻¹ * s * r = r⁻¹ * (r * s⁻¹ * r⁻¹) * r := by rw [hri]
      _ = s⁻¹ := by group
  have hFri : F r * s⁻¹ * (F r)⁻¹ = s := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg (fun x : D => x⁻¹) hFr
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  apply (mul_inv_eq_iff_eq_mul).mp
  calc
    (F r * r⁻¹) * s * (F r * r⁻¹)⁻¹ =
        F r * (r⁻¹ * s * r) * (F r)⁻¹ := by group
    _ = s := by rw [hr', hFri]

/-- Apply positive Lang on the actual connected-centralizer kernel to the
inverse LEFT defect. The correction itself is retained in the conclusion. -/
theorem corrected_inverter
    {D A : Type*} [Group D] [Group A]
    (F : D →* D) (s : D) (hFs : F s = s)
    (p : Subgroup.centralizer ({s} : Set D) →* A)
    (hLang : ∀ d : p.ker, ∃ c : p.ker,
      ((c : Subgroup.centralizer ({s} : Set D)) : D)⁻¹ *
          F ((c : Subgroup.centralizer ({s} : Set D)) : D) =
        ((d : Subgroup.centralizer ({s} : Set D)) : D))
    (r : D) (hr : r * s * r⁻¹ = s⁻¹)
    (hcomponent : ∀ d : Subgroup.centralizer ({s} : Set D),
      (d : D) = F r * r⁻¹ → p d = 1) :
    ∃ c : p.ker,
      let h := ((c : Subgroup.centralizer ({s} : Set D)) : D) * r
      F h = h ∧ h * s * h⁻¹ = s⁻¹ := by
  let d0 : Subgroup.centralizer ({s} : Set D) :=
    ⟨F r * r⁻¹, inverter_defect_mem F s r hFs hr⟩
  let d : p.ker := ⟨d0, hcomponent d0 rfl⟩
  obtain ⟨c, hc⟩ := hLang d⁻¹
  let cD : D := ((c : Subgroup.centralizer ({s} : Set D)) : D)
  have hcF : cD⁻¹ * F cD = (F r * r⁻¹)⁻¹ := hc
  have hFc : F cD = cD * (F r * r⁻¹)⁻¹ := by
    calc
      F cD = cD * (cD⁻¹ * F cD) := by group
      _ = cD * (F r * r⁻¹)⁻¹ := by rw [hcF]
  have hcs : Commute cD s :=
    Subgroup.mem_centralizer_singleton_iff.mp c.val.property
  refine ⟨c, ?_, ?_⟩
  · change F (cD * r) = cD * r
    rw [map_mul, hFc]
    group
  · change (cD * r) * s * (cD * r)⁻¹ = s⁻¹
    calc
      (cD * r) * s * (cD * r)⁻¹ = cD * (r * s * r⁻¹) * cD⁻¹ := by group
      _ = cD * s⁻¹ * cD⁻¹ := by rw [hr]
      _ = s⁻¹ := by rw [hcs.inv_right.eq]; group

/-- The literal component equations select r or g*r, and Lang corrects the
selected element. No rationality of either uncorrected element is supplied. -/
theorem original_component_inverter
    {D A : Type*} [Group D] [Group A]
    (F : D →* D) (s : D) (hFs : F s = s)
    (p : Subgroup.centralizer ({s} : Set D) →* A)
    (hLang : ∀ d : p.ker, ∃ c : p.ker,
      ((c : Subgroup.centralizer ({s} : Set D)) : D)⁻¹ *
          F ((c : Subgroup.centralizer ({s} : Set D)) : D) =
        ((d : Subgroup.centralizer ({s} : Set D)) : D))
    (k : A) (g reflection : D) (c : ℕ) (y tau : Bool)
    (hk2 : k ^ 2 = 1)
    (hinverts : reflection * s * reflection⁻¹ = s⁻¹)
    (hgcentral : Commute g s)
    (hcomponentR : ∀ d : Subgroup.centralizer ({s} : Set D),
      (d : D) = F reflection * reflection⁻¹ → p d = k ^ (c * y.toNat))
    (hcomponentGR : ∀ d : Subgroup.centralizer ({s} : Set D),
      (d : D) = F (g * reflection) * (g * reflection)⁻¹ →
        p d = k ^ (tau.toNat + c * y.toNat))
    (hcase : c % 2 = 0 ∨ y = false ∨ tau = true) :
    ∃ g0 : D, (g0 = reflection ∨ g0 = g * reflection) ∧
      ∃ correction : p.ker,
        let h := ((correction : Subgroup.centralizer ({s} : Set D)) : D) * g0
        F h = h ∧ h * s * h⁻¹ = s⁻¹ := by
  by_cases heven : c % 2 = 0
  · have hkcy : k ^ (c * y.toNat) = 1 := by
      rw [pow_mul, pow_eq_pow_mod c hk2, heven, pow_zero, one_pow]
    obtain ⟨correction, hF, hi⟩ := corrected_inverter F s hFs p hLang reflection
      hinverts (fun d hd => (hcomponentR d hd).trans hkcy)
    exact ⟨reflection, Or.inl rfl, correction, hF, hi⟩
  by_cases hy : y = false
  · have hkcy : k ^ (c * y.toNat) = 1 := by simp only [hy, Bool.toNat_false, Nat.mul_zero, pow_zero]
    obtain ⟨correction, hF, hi⟩ := corrected_inverter F s hFs p hLang reflection
      hinverts (fun d hd => (hcomponentR d hd).trans hkcy)
    exact ⟨reflection, Or.inl rfl, correction, hF, hi⟩
  have hy' : y = true := by cases y <;> simp_all
  have ht : tau = true := (hcase.resolve_left heven).resolve_left hy
  have hc1 : c % 2 = 1 := by have := Nat.mod_lt c (by decide : 0 < 2); omega
  have hkcy : k ^ (tau.toNat + c * y.toNat) = 1 := by
    simp only [ht, hy', Bool.toNat_true, Nat.mul_one, pow_add]
    rw [pow_eq_pow_mod c hk2, hc1]
    simp only [pow_one]
    rw [← pow_two, hk2]
  have hgr : (g * reflection) * s * (g * reflection)⁻¹ = s⁻¹ := by
    calc
      (g * reflection) * s * (g * reflection)⁻¹ =
          g * (reflection * s * reflection⁻¹) * g⁻¹ := by group
      _ = g * s⁻¹ * g⁻¹ := by rw [hinverts]
      _ = s⁻¹ := by rw [hgcentral.inv_right.eq]; group
  obtain ⟨correction, hF, hi⟩ := corrected_inverter F s hFs p hLang (g * reflection)
    hgr (fun d hd => (hcomponentGR d hd).trans hkcy)
  exact ⟨g * reflection, Or.inr rfl, correction, hF, hi⟩

/-- The original SAME-s rational-power application with component-group
defects and connected-centralizer Lang. The chosen uncorrected representative
and its connected correction are retained, without a torus claim. -/
theorem original_rational_power
    {D A Z : Type*} [Group D] [Group A] [Group Z]
    (F : D →* D) (s : D) (hFs : F s = s)
    (p : Subgroup.centralizer ({s} : Set D) →* A)
    (hLang : ∀ d : p.ker, ∃ correction : p.ker,
      ((correction : Subgroup.centralizer ({s} : Set D)) : D)⁻¹ *
          F ((correction : Subgroup.centralizer ({s} : Set D)) : D) =
        ((d : Subgroup.centralizer ({s} : Set D)) : D))
    (k : A) (g reflection : D) (c u b : ℕ) (y tau : Bool)
    (hk2 : k ^ 2 = 1)
    (hinverts : 0 < c → reflection * s * reflection⁻¹ = s⁻¹)
    (hgcentral : Commute g s)
    (hcomponentR : ∀ d : Subgroup.centralizer ({s} : Set D),
      (d : D) = F reflection * reflection⁻¹ → p d = k ^ (c * y.toNat))
    (hcomponentGR : ∀ d : Subgroup.centralizer ({s} : Set D),
      (d : D) = F (g * reflection) * (g * reflection)⁻¹ →
        p d = k ^ (tau.toNat + c * y.toNat))
    (hs4 : s ^ 4 = 1) (hs2 : c = 0 → s ^ 2 = 1) (hb : Odd b)
    (kappa : Z →* ℂˣ) (omega : Z) (sigma : ℂ → ℂ)
    (hcharge : tau = false → (kappa omega : ℂ) = (-1) ^ u * Complex.I ^ (c * y.toNat))
    (hfixed : sigma (kappa omega) = (kappa omega : ℂ))
    (hpower : sigma (kappa omega) = (kappa omega : ℂ) ^ b) :
    ∃ g0 : D, (g0 = 1 ∨ g0 = reflection ∨ g0 = g * reflection) ∧
      ∃ correction : p.ker,
        let h := ((correction : Subgroup.centralizer ({s} : Set D)) : D) * g0
        F h = h ∧ h * s ^ b * h⁻¹ = s := by
  have hb2 : b % 2 = 1 := Nat.odd_iff.mp hb
  by_cases hc0 : c = 0
  · have hsb : s ^ b = s := by rw [pow_eq_pow_mod b (hs2 hc0), hb2, pow_one]
    refine ⟨1, Or.inl rfl, 1, ?_, ?_⟩ <;> simp [hsb]
  have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by
    have := Nat.mod_lt b (by decide : 0 < 4)
    omega
  rcases hb4 with hb1 | hb3
  · have hsb : s ^ b = s := by rw [pow_eq_pow_mod b hs4, hb1, pow_one]
    refine ⟨1, Or.inl rfl, 1, ?_, ?_⟩ <;> simp [hsb]
  have hcase : c % 2 = 0 ∨ y = false ∨ tau = true := by
    by_contra hn
    have hc : Odd c := Nat.odd_iff.mpr (by
      have := Nat.mod_lt c (by decide : 0 < 2)
      omega)
    have hy : y = true := by
      cases y with
      | false => exact (hn (Or.inr (Or.inl rfl))).elim
      | true => rfl
    have ht : tau = false := by
      cases tau with
      | false => rfl
      | true => exact (hn (Or.inr (Or.inr rfl))).elim
    have hq : (kappa omega : ℂ) = (-1) ^ u * Complex.I ^ c := by
      simpa [hy] using hcharge ht
    have he := OddDOriginalRationalPowerR57.original_charge_exponent u c b hc
      (kappa omega) hq (hpower.symm.trans hfixed)
    omega
  obtain ⟨g0, hg0, correction, hF, hi⟩ := original_component_inverter F s hFs p
    hLang k g reflection c y tau hk2 (hinverts hcpos) hgcentral
    hcomponentR hcomponentGR hcase
  have hs3 : s ^ 3 = s⁻¹ := by
    calc
      s ^ 3 = s ^ 4 * s⁻¹ := by group
      _ = s⁻¹ := by rw [hs4, one_mul]
  have hsb : s ^ b = s⁻¹ := by rw [pow_eq_pow_mod b hs4, hb3, hs3]
  refine ⟨g0, Or.inr hg0, correction, hF, ?_⟩
  rw [hsb]
  have he := congrArg (fun z : D => z⁻¹) hi
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using he

end Feit.OddDOriginalLangRationalPowerR57
