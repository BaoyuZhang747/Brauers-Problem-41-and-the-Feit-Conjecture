import Feit.OddDOriginalLangRationalPowerR57

/-! Apply the fixed-point surjectivity of the SAME dual regular embedding
(GM 1.7.12, retained UIT-S6) to the rational conjugator constructed from the
original component defects and connected-centralizer Lang. Its central torus kernel and actual Frobenius square
remain explicit applicability data. The rational kernel element is constructed
in the order sTilde^-1 * hTilde * sTilde^b * hTilde^-1.
No kernel-line correspondence or canonical Jordan covariance is asserted. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalRationalKernelLiftR57

/-- Lift the SAME rational conjugator through the actual dual regular embedding
and construct its rational central kernel discrepancy. -/
theorem lifted_kernel_difference
    {D Dtilde : Type*} [Group D] [Group Dtilde]
    (Fdual : D →* D) (Ftilde : Dtilde →* Dtilde) (q : Dtilde →* D)
    (hfixedLift : ∀ h : D, Fdual h = h →
      ∃ hTilde : Dtilde, Ftilde hTilde = hTilde ∧ q hTilde = h)
    (hkernelCentral : ∀ z : Dtilde, q z = 1 → ∀ t : Dtilde, Commute z t)
    (s : D) (sTilde : Dtilde) (b : ℕ)
    (hqs : q sTilde = s) (hFs : Ftilde sTilde = sTilde)
    (h : D) (hFh : Fdual h = h) (hconj : h * s ^ b * h⁻¹ = s) :
    ∃ hTilde z : Dtilde,
      Ftilde hTilde = hTilde ∧ q hTilde = h ∧
      z = sTilde⁻¹ * hTilde * sTilde ^ b * hTilde⁻¹ ∧
      q z = 1 ∧ Ftilde z = z ∧ (∀ t : Dtilde, Commute z t) ∧
      hTilde * sTilde ^ b * hTilde⁻¹ = sTilde * z := by
  obtain ⟨hTilde, hFhTilde, hqhTilde⟩ := hfixedLift h hFh
  let z := sTilde⁻¹ * hTilde * sTilde ^ b * hTilde⁻¹
  have hqz : q z = 1 := by
    dsimp only [z]
    simp only [map_mul, map_inv, map_pow, hqs, hqhTilde]
    calc
      s⁻¹ * h * s ^ b * h⁻¹ = s⁻¹ * (h * s ^ b * h⁻¹) := by group
      _ = 1 := by rw [hconj, inv_mul_cancel]
  have hFz : Ftilde z = z := by
    dsimp only [z]
    simp only [map_mul, map_inv, map_pow, hFs, hFhTilde]
  refine ⟨hTilde, z, hFhTilde, hqhTilde, rfl, hqz, hFz,
    hkernelCentral z hqz, ?_⟩
  dsimp only [z]
  group

/-- Original same-parameter caller: derive the rational conjugator from the
actual component defects and connected-centralizer Lang, then lift that SAME
conjugator. Retain g0 and its left correction; neither is assumed rational. -/
theorem original_rational_kernel_lift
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
    (hpower : sigma (kappa omega) = (kappa omega : ℂ) ^ b)
    {Dtilde : Type*} [Group Dtilde]
    (Ftilde : Dtilde →* Dtilde) (q : Dtilde →* D)
    (hfixedLift : ∀ h : D, F h = h →
      ∃ hTilde : Dtilde, Ftilde hTilde = hTilde ∧ q hTilde = h)
    (hkernelCentral : ∀ z : Dtilde, q z = 1 → ∀ t : Dtilde, Commute z t)
    (sTilde : Dtilde) (hqs : q sTilde = s) (hFsTilde : Ftilde sTilde = sTilde) :
    ∃ g0 : D, (g0 = 1 ∨ g0 = reflection ∨ g0 = g * reflection) ∧
      ∃ correction : p.ker,
        let h := ((correction : Subgroup.centralizer ({s} : Set D)) : D) * g0
        F h = h ∧ h * s ^ b * h⁻¹ = s ∧
        ∃ hTilde z : Dtilde,
          Ftilde hTilde = hTilde ∧ q hTilde = h ∧
          z = sTilde⁻¹ * hTilde * sTilde ^ b * hTilde⁻¹ ∧
          q z = 1 ∧ Ftilde z = z ∧ (∀ t : Dtilde, Commute z t) ∧
          hTilde * sTilde ^ b * hTilde⁻¹ = sTilde * z := by
  obtain ⟨g0, hg0, correction, hFh, hconj⟩ :=
    OddDOriginalLangRationalPowerR57.original_rational_power F s hFs p hLang
      k g reflection c u b y tau hk2 hinverts hgcentral hcomponentR hcomponentGR
      hs4 hs2 hb kappa omega sigma hcharge hfixed hpower
  let h : D := ((correction : Subgroup.centralizer ({s} : Set D)) : D) * g0
  obtain ⟨hTilde, z, hFhTilde, hqhTilde, hz, hqz, hFz, hzc, he⟩ :=
    lifted_kernel_difference F Ftilde q hfixedLift hkernelCentral s sTilde b
      hqs hFsTilde h hFh hconj
  exact ⟨g0, hg0, correction, hFh, hconj, hTilde, z,
    hFhTilde, hqhTilde, hz, hqz, hFz, hzc, he⟩

end Feit.OddDOriginalRationalKernelLiftR57
