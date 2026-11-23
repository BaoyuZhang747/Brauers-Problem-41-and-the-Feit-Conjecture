import Feit.OddDOriginalY0FixedCentreR67
import Feit.OddDOriginalDiagonalAmbientR57

/-! The actual y0 fixed-centre regular model, with its original finite Spin image.
The positive Lang law is the precise cited application on the SAME standard
connected Spin model and pinned field/graph map. It is not inferred from bare
group data. No packet, scalar discrepancy, or Reg-to-Inn outcome is an input. -/
noncomputable section
set_option Elab.async false

namespace Feit.OddDOriginalY0RegularBoundaryR69
open OddDOriginalY0NaturalCoverPairingR67
open OddDOriginalY0FixedCentreR67 OddDOriginalDiagonalQuotientR57
open OddDOriginalEquivariantSpinEmbeddingR59 CentralQuotientFixedObstruction

private def fixedModelEquiv
    {H T : Type} [Group H] [CommGroup T]
    (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
    (hf : ∀ x ∈ diagonalKernel j, (FH.prodMap FT) x = x) :
    (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus (MonoidHom.id _) ≃*
      targetFixed (diagonalKernel j) (FH.prodMap FT) hf where
  toFun x := ⟨x.val, by
    change quotientEndomorphism (diagonalKernel j) (FH.prodMap FT) hf x.val = x.val
    rw [← quotient_frobenius_eq j FH FT FZ hFZ hjF hf]
    exact x.property⟩
  invFun x := ⟨x.val, by
    change quotientFrobenius j FH FT FZ hFZ hjF x.val = x.val
    rw [quotient_frobenius_eq j FH FT FZ hFZ hjF hf]
    exact x.property⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl
  map_mul' x y := Subtype.ext rfl

private theorem spin_image_transport
    {H T : Type} [Group H] [CommGroup T]
    (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
    (hf : ∀ x ∈ diagonalKernel j, (FH.prodMap FT) x = x)
    (x : (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus (MonoidHom.id _)) :
    fixedModelEquiv j FH FT FZ hFZ hjF hf x ∈ spinImage j FH FT hf ↔
      x ∈ (rationalSpin j FH FT FZ hFZ hjF).range := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, ?_⟩
    apply Subtype.ext
    exact congrArg Subtype.val hh
  · rintro ⟨h, rfl⟩
    refine ⟨h, ?_⟩
    apply Subtype.ext
    rfl

private theorem pinned_lang_transport
    {H HStandard : Type} [Group H] [Group HStandard]
    (FH : H →* H) (phiPinned graphPinned : MulAut HStandard)
    (f : ℕ) (primalTwist : Bool) (ePin : H ≃* HStandard)
    (hPinnedF : ∀ h, ePin (FH h) =
      (phiPinned ^ f * graphPinned ^ primalTwist.toNat) (ePin h))
    (hLangPinned : ∀ h : HStandard, ∃ a : HStandard,
      (phiPinned ^ f * graphPinned ^ primalTwist.toNat) a * a⁻¹ = h) :
    ∀ h : H, ∃ a : H, FH a * a⁻¹ = h := by
  intro h
  obtain ⟨a, ha⟩ := hLangPinned (ePin h)
  refine ⟨ePin.symm a, ?_⟩
  apply ePin.injective
  rw [map_mul, map_inv, hPinnedF, ePin.apply_symm_apply]
  exact ha

/-- The SAME original regular boundary, derived through the actual fixed Spin
and central-torus images. The only extra background application is Lang on
the actual standard pinned Spin model; the final packet attachment is separate. -/
theorem original_y0_regular_boundary
    {KCharge VPrimal APrimal : Type*} [Field KCharge] [AddCommGroup VPrimal]
    [Module KCharge VPrimal] [FiniteDimensional KCharge VPrimal]
    [Ring APrimal] [Algebra KCharge APrimal]
    {G HPrimal TReg HStandard : Type} [Group G] [Group HPrimal]
    [CommGroup TReg] [Group HStandard]
    (N : Subgroup G) (rankS cParam : ℕ) (hs : 2 ≤ rankS)
    (QPrimal : QuadraticForm KCharge VPrimal)
    (BPrimal : Module.Basis
      (Fin (2 * rankS ^ 2 + cParam) ⊕ Fin (2 * rankS ^ 2 + cParam)) KCharge VPrimal)
    (SOPrimal : Subgroup (VPrimal ≃ₗ[KCharge] VPrimal))
    (cliffPrimal : HPrimal →* APrimal)
    (primalCover : NaturalCoverInput (2 * rankS ^ 2 + cParam)
      QPrimal BPrimal SOPrimal cliffPrimal)
    (iN : N →* HPrimal) (hInjectiveN : Function.Injective iN)
    (iNZ : Subgroup.center N →* Subgroup.center HPrimal)
    (hCentreInclusion : ∀ z : Subgroup.center N, (iNZ z : HPrimal) = iN (z : N))
    (z0 omega : Subgroup.center N) (hz02 : z0 ^ 2 = 1) (hz0ne : z0 ≠ 1)
    (hPrimalScalar : cliffPrimal (iN (z0 : N)) = -1)
    (EPrimal : Module.Basis (Fin (2 * (2 * rankS ^ 2 + cParam))) KCharge VPrimal)
    (hPrimalUnit : ∀ i, QPrimal (EPrimal i) = 1)
    (hPrimalOrthogonal : ∀ i j, i ≠ j → QPrimal (EPrimal i + EPrimal j) = 2)
    (volumeCoeff : KChargeˣ)
    (hPrimalVolume : cliffPrimal (iN (omega : N)) =
      algebraMap KCharge APrimal (volumeCoeff : KCharge) *
        (List.ofFn (fun i => primalCover.iota (EPrimal i))).prod)
    (zetaCharge : KCharge) (hZetaCharge : IsPrimitiveRoot zetaCharge 8)
    (FPrimal : HPrimal →* HPrimal)
    (hFixedPointsN : ∀ h, FPrimal h = h ↔ ∃ n : N, iN n = h)
    (jReg : Subgroup.center HPrimal →* TReg) (FTReg : TReg →* TReg)
    (FZPrimal : Subgroup.center HPrimal →* Subgroup.center HPrimal)
    (hFZPrimal : ∀ z : Subgroup.center HPrimal,
      FPrimal (z : HPrimal) = (FZPrimal z : HPrimal))
    (hjFReg : ∀ z : Subgroup.center HPrimal, FTReg (jReg z) = jReg (FZPrimal z))
    (phiPinned graphPinned : MulAut HStandard) (fCharge : ℕ) (primalTwist : Bool)
    (ePin : HPrimal ≃* HStandard)
    (hPinnedF : ∀ h, ePin (FPrimal h) =
      (phiPinned ^ fCharge * graphPinned ^ primalTwist.toNat) (ePin h))
    (modelReg : G ≃*
      (quotientFrobenius jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg).eqLocus
        (MonoidHom.id ((HPrimal × TReg) ⧸ diagonalKernel jReg)))
    (hNmodel : N = (rationalSpin jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg).range.comap
      modelReg.toMonoidHom)
    (hLangTReg : ∀ t : TReg, ∃ b : TReg, FTReg b * b⁻¹ = t)
    (hLangPinned : ∀ h : HStandard, ∃ a : HStandard,
      (phiPinned ^ fCharge * graphPinned ^ primalTwist.toNat) a * a⁻¹ = h) :
    ∃ (hf : ∀ x ∈ diagonalKernel jReg, (FPrimal.prodMap FTReg) x = x)
      (eFixed : (quotientFrobenius jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg).eqLocus
          (MonoidHom.id ((HPrimal × TReg) ⧸ diagonalKernel jReg)) ≃*
        targetFixed (diagonalKernel jReg) (FPrimal.prodMap FTReg) hf),
      (∀ x, (eFixed x).val = x.val) ∧
      let modelFixed := modelReg.trans eFixed
      let T0 := (torusImage jReg FPrimal FTReg hf).comap modelFixed.toMonoidHom
      let q := (boundary jReg FPrimal FTReg hf).comp modelFixed.toMonoidHom
      N = (spinImage jReg FPrimal FTReg hf).comap modelFixed.toMonoidHom ∧
      Function.Surjective q ∧ q.ker = N ⊔ T0 ∧ T0 ≤ Subgroup.center G ∧
      Nat.card (diagonalKernel jReg) = 4 := by
  have hr : 1 ≤ rankS := by omega
  have hsq : 1 ≤ rankS * rankS := Nat.mul_le_mul hr hr
  have hn : 2 ≤ 2 * rankS ^ 2 + cParam := by
    rw [pow_two]
    omega
  obtain ⟨hwords, hz, hzz, hw, hwz, _⟩ := original_four_centre_words
    (hn := hn) (Q := QPrimal) (B := BPrimal) (SO := SOPrimal)
    (cliffPrimal := cliffPrimal) (primalCover := primalCover)
    (iN := iN) (hInjectiveN := hInjectiveN) (iNZ := iNZ)
    (hCentreInclusion := hCentreInclusion) (z0 := z0) (omega := omega)
    (hz02 := hz02) (hz0ne := hz0ne) (hPrimalScalar := hPrimalScalar)
    (EPrimal := EPrimal) (hPrimalUnit := hPrimalUnit)
    (hPrimalOrthogonal := hPrimalOrthogonal) (volumeCoeff := volumeCoeff)
    (hPrimalVolume := hPrimalVolume) (zeta := zetaCharge) (hZeta := hZetaCharge)
  obtain ⟨_, _, hH, _, hT, _⟩ := original_fixed_centre
    (hn := hn) (Q := QPrimal) (B := BPrimal) (SO := SOPrimal)
    (cliffPrimal := cliffPrimal) (primalCover := primalCover)
    (iN := iN) (hInjectiveN := hInjectiveN) (iNZ := iNZ)
    (hCentreInclusion := hCentreInclusion) (z0 := z0) (omega := omega)
    (hz02 := hz02) (hz0ne := hz0ne) (hPrimalScalar := hPrimalScalar)
    (EPrimal := EPrimal) (hPrimalUnit := hPrimalUnit)
    (hPrimalOrthogonal := hPrimalOrthogonal) (volumeCoeff := volumeCoeff)
    (hPrimalVolume := hPrimalVolume) (zeta := zetaCharge) (hZeta := hZetaCharge)
    FPrimal hFixedPointsN jReg FTReg FZPrimal hFZPrimal hjFReg
  let hf := diagonal_fixed jReg FPrimal FTReg (iNZ z0) (iNZ omega) hwords
    (hH _) (hH _) (hT _) (hT _)
  let eFixed := fixedModelEquiv jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg hf
  let modelFixed := modelReg.trans eFixed
  let T0 := (torusImage jReg FPrimal FTReg hf).comap modelFixed.toMonoidHom
  have hN : N = (spinImage jReg FPrimal FTReg hf).comap modelFixed.toMonoidHom := by
    apply Subgroup.ext
    intro g
    rw [hNmodel]
    exact (spin_image_transport jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg hf
      (modelReg g)).symm
  have hLangH := pinned_lang_transport FPrimal phiPinned graphPinned fCharge primalTwist
    ePin hPinnedF hLangPinned
  refine ⟨hf, eFixed, ?_, ?_⟩
  · intro x
    rfl
  · exact ⟨hN, OddDOriginalDiagonalAmbientR57.original_ambient_data
      jReg FPrimal FTReg (iNZ z0) (iNZ omega) hz hzz hw hwz hwords
      (hH _) (hH _) (hT _) (hT _) hLangH hLangTReg modelFixed N T0 hN rfl⟩

end Feit.OddDOriginalY0RegularBoundaryR69
