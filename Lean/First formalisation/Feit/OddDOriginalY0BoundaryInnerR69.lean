import Feit.OddDOriginalY0RegularBoundaryR69
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! The original SAME regular boundary, with its kernel acting by inner
automorphisms of the SAME finite Spin image N. This does not prove that a
character-fixed regular factor belongs to that kernel. -/
noncomputable section
set_option Elab.async false

namespace Feit.OddDOriginalY0BoundaryInnerR69
open OddDOriginalY0NaturalCoverPairingR67 OddDOriginalDiagonalQuotientR57
open OddDOriginalEquivariantSpinEmbeddingR59 CentralQuotientFixedObstruction

theorem original_y0_boundary_kernel_inner
    {KCharge VPrimal APrimal : Type*} [Field KCharge] [AddCommGroup VPrimal]
    [Module KCharge VPrimal] [FiniteDimensional KCharge VPrimal]
    [Ring APrimal] [Algebra KCharge APrimal]
    {G HPrimal TReg HStandard : Type} [Group G] [Group HPrimal]
    [CommGroup TReg] [Group HStandard]
    (N : Subgroup G) [N.Normal] (rankS cParam : ℕ) (hs : 2 ≤ rankS)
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
      Nat.card (diagonalKernel jReg) = 4 ∧
      (∀ a : G, q a = 1 → ∃ n : N,
        (MulAut.conjNormal a : MulAut N) = MulAut.conj n) := by
  obtain ⟨hf, eFixed, hValue, hData⟩ :=
    OddDOriginalY0RegularBoundaryR69.original_y0_regular_boundary
    (KCharge := KCharge) (VPrimal := VPrimal) (APrimal := APrimal) (G := G)
    (HPrimal := HPrimal) (TReg := TReg) (HStandard := HStandard) (N := N)
    (rankS := rankS) (cParam := cParam) (hs := hs) (QPrimal := QPrimal)
    (BPrimal := BPrimal) (SOPrimal := SOPrimal) (cliffPrimal := cliffPrimal) (primalCover := primalCover)
    (iN := iN) (hInjectiveN := hInjectiveN) (iNZ := iNZ) (hCentreInclusion := hCentreInclusion)
    (z0 := z0) (omega := omega) (hz02 := hz02) (hz0ne := hz0ne)
    (hPrimalScalar := hPrimalScalar) (EPrimal := EPrimal) (hPrimalUnit := hPrimalUnit) (hPrimalOrthogonal := hPrimalOrthogonal)
    (volumeCoeff := volumeCoeff) (hPrimalVolume := hPrimalVolume) (zetaCharge := zetaCharge) (hZetaCharge := hZetaCharge)
    (FPrimal := FPrimal) (hFixedPointsN := hFixedPointsN) (jReg := jReg) (FTReg := FTReg)
    (FZPrimal := FZPrimal) (hFZPrimal := hFZPrimal) (hjFReg := hjFReg) (phiPinned := phiPinned)
    (graphPinned := graphPinned) (fCharge := fCharge) (primalTwist := primalTwist) (ePin := ePin)
    (hPinnedF := hPinnedF) (modelReg := modelReg) (hNmodel := hNmodel) (hLangTReg := hLangTReg)
    (hLangPinned := hLangPinned)
  let modelFixed := modelReg.trans eFixed
  let T0 := (torusImage jReg FPrimal FTReg hf).comap modelFixed.toMonoidHom
  let q := (boundary jReg FPrimal FTReg hf).comp modelFixed.toMonoidHom
  change N = (spinImage jReg FPrimal FTReg hf).comap modelFixed.toMonoidHom ∧
    Function.Surjective q ∧ q.ker = N ⊔ T0 ∧ T0 ≤ Subgroup.center G ∧
    Nat.card (diagonalKernel jReg) = 4 at hData
  obtain ⟨hN, honto, hker, hT, hcard⟩ := hData
  refine ⟨hf, eFixed, hValue, ?_⟩
  change N = (spinImage jReg FPrimal FTReg hf).comap modelFixed.toMonoidHom ∧
    Function.Surjective q ∧ q.ker = N ⊔ T0 ∧ T0 ≤ Subgroup.center G ∧
    Nat.card (diagonalKernel jReg) = 4 ∧
    (∀ a : G, q a = 1 → ∃ n : N,
      (MulAut.conjNormal a : MulAut N) = MulAut.conj n)
  refine ⟨hN, honto, hker, hT, hcard, ?_⟩
  intro a ha
  have haKer : a ∈ q.ker := ha
  have haSup : a ∈ N ⊔ T0 := by
    rw [← hker]
    exact haKer
  obtain ⟨n, hn, t, ht, hnt⟩ := Subgroup.mem_sup_of_normal_left.mp haSup
  have hct : (MulAut.conjNormal t : MulAut N) = 1 := by
    apply MulEquiv.ext
    intro y
    apply Subtype.ext
    change t * (y : G) * t⁻¹ = (y : G)
    calc
      t * (y : G) * t⁻¹ = ((y : G) * t) * t⁻¹ :=
        congrArg (fun z : G => z * t⁻¹) (Subgroup.mem_center_iff.mp (hT ht) (y : G)).symm
      _ = y := by simp only [mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨⟨n, hn⟩, ?_⟩
  calc
    (MulAut.conjNormal a : MulAut N) = MulAut.conjNormal (n * t) :=
      congrArg (fun x : G => (MulAut.conjNormal x : MulAut N)) hnt.symm
    _ = MulAut.conjNormal n * MulAut.conjNormal t :=
      map_mul (MulAut.conjNormal : G →* MulAut N) n t
    _ = MulAut.conjNormal n := by rw [hct, mul_one]
    _ = MulAut.conj (⟨n, hn⟩ : N) := MulAut.conjNormal_val (h := (⟨n, hn⟩ : N))

end Feit.OddDOriginalY0BoundaryInnerR69
