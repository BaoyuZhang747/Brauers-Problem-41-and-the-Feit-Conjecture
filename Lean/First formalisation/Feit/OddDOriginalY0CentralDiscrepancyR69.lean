import Feit.OddDOriginalRationalKernelLiftR57

/-! Central-ratio comparison for the SAME dual regular embedding.
The uniform fixed-point lifting clause is the precise GM1.7.12 / UIT-S6
application. Its actual dual-model interpretation remains an applicability
obligation. No injective Spin embedding, whole-centre image, or rationality of
the geometric Spin words is used in this comparison. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalY0CentralDiscrepancyR69

private theorem conjugation_eq_of_central_ratio
    {G : Type*} [Group G] (a b x : G)
    (hcentral : ∀ t : G, Commute (a * b⁻¹) t) :
    a * x * a⁻¹ = b * x * b⁻¹ := by
  calc
    a * x * a⁻¹ = (a * b⁻¹) * (b * x * b⁻¹) * (a * b⁻¹)⁻¹ := by group
    _ = b * x * b⁻¹ := by
      rw [(hcentral (b * x * b⁻¹)).eq, mul_assoc, mul_inv_cancel, mul_one]

/-- Compare both arbitrary lifts through the actual central-kernel square.
The Spin word equation is transported; neither chosen lift is assumed to be
the image of a rational Spin point. -/
theorem conjugation_from_same_projection
    {H D Dtilde : Type*} [Group H] [Group D] [Group Dtilde]
    (p : H →* D) (j : H →* Dtilde) (q : Dtilde →* D)
    (hqj : q.comp j = p)
    (hkernelCentral : ∀ v : Dtilde, q v = 1 → ∀ t : Dtilde, Commute v t)
    (u S delta : H) (hword : u * S * u⁻¹ = delta * S)
    (hTilde sTilde : Dtilde) (hqu : q hTilde = p u) (hqs : q sTilde = p S) :
    hTilde * sTilde * hTilde⁻¹ = j delta * sTilde := by
  have hsquare (v : H) : q (j v) = p v :=
    congrArg (fun h : H →* D => h v) hqj
  have hqratio : q (hTilde * (j u)⁻¹) = 1 := by
    rw [map_mul, map_inv, hqu, hsquare, mul_inv_cancel]
  have hchange := conjugation_eq_of_central_ratio hTilde (j u) sTilde
    (hkernelCentral _ hqratio)
  let v : Dtilde := sTilde * (j S)⁻¹
  have hqv : q v = 1 := by
    dsimp only [v]
    rw [map_mul, map_inv, hqs, hsquare, mul_inv_cancel]
  have hvc : ∀ t : Dtilde, Commute v t := hkernelCentral v hqv
  have hsFactor : sTilde = v * j S := by dsimp only [v]; group
  have hwordj : j u * j S * (j u)⁻¹ = j delta * j S := by
    simpa only [map_mul, map_inv] using congrArg j hword
  calc
    hTilde * sTilde * hTilde⁻¹ = j u * sTilde * (j u)⁻¹ := hchange
    _ = j u * (v * j S) * (j u)⁻¹ := by rw [hsFactor]
    _ = (j u * v) * j S * (j u)⁻¹ := by group
    _ = (v * j u) * j S * (j u)⁻¹ := by rw [(hvc (j u)).eq]
    _ = v * (j u * j S * (j u)⁻¹) := by group
    _ = v * (j delta * j S) := by rw [hwordj]
    _ = (v * j delta) * j S := by group
    _ = (j delta * v) * j S := by rw [(hvc (j delta)).eq]
    _ = j delta * sTilde := by rw [mul_assoc, ← hsFactor]

/-- The exact rational regular lift has discrepancy equal to the image of
the SAME Spin word factor. The selected kernel element is derived, not an
input. The cached R57 discrepancy orientation is preserved literally. -/
theorem rational_lift_discrepancy
    {H D Dtilde : Type*} [Group H] [Group D] [Group Dtilde]
    (p : H →* D) (j : H →* Dtilde) (q : Dtilde →* D)
    (hqj : q.comp j = p)
    (Fdual : D →* D) (Ftilde : Dtilde →* Dtilde)
    (hfixedLift : ∀ h : D, Fdual h = h →
      ∃ hTilde : Dtilde, Ftilde hTilde = hTilde ∧ q hTilde = h)
    (hkernelCentral : ∀ v : Dtilde, q v = 1 → ∀ t : Dtilde, Commute v t)
    (u S delta : H) (hword : u * S * u⁻¹ = delta * S)
    (hFu : Fdual (p u) = p u) (hcentral : Commute (p u) (p S))
    (sTilde : Dtilde) (hqs : q sTilde = p S) (hFs : Ftilde sTilde = sTilde) :
    ∃ hTilde : Dtilde,
      Ftilde hTilde = hTilde ∧ q hTilde = p u ∧
      sTilde⁻¹ * hTilde * sTilde * hTilde⁻¹ = j delta ∧
      q (j delta) = 1 ∧ Ftilde (j delta) = j delta ∧
      (∀ t : Dtilde, Commute (j delta) t) ∧
      hTilde * sTilde * hTilde⁻¹ = j delta * sTilde := by
  have hconj : p u * (p S) ^ (1 : ℕ) * (p u)⁻¹ = p S := by
    rw [pow_one, hcentral.eq, mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨hTilde, z, hFh, hqh, hz, hqz, hFz, hzc, he⟩ :=
    OddDOriginalRationalKernelLiftR57.lifted_kernel_difference
      Fdual Ftilde q hfixedLift hkernelCentral (p S) sTilde 1
      hqs hFs (p u) hFu hconj
  have htransfer := conjugation_from_same_projection p j q hqj hkernelCentral
    u S delta hword hTilde sTilde hqh hqs
  have he' : hTilde * sTilde * hTilde⁻¹ = sTilde * z := by
    simpa only [pow_one] using he
  have hzImage : z = j delta :=
    mul_right_cancel ((hzc sTilde).eq.trans (he'.symm.trans htransfer))
  refine ⟨hTilde, hFh, hqh, ?_, ?_, ?_, ?_, htransfer⟩
  · simpa only [pow_one] using hz.symm.trans hzImage
  · rw [← hzImage]; exact hqz
  · rw [← hzImage]; exact hFz
  · rw [← hzImage]; exact hzc

end Feit.OddDOriginalY0CentralDiscrepancyR69
