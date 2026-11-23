import Feit.OddDOriginalY0CentralDiscrepancyR69
import Feit.OddDOriginalY0RationalComponentRepresentativesR69
import Feit.OddDOriginalY0KSpinWordR69

/-! SAME original y=0 rational representatives and their two regular-cover
discrepancies. One accepted rational-parent call retains its geometric gSpin
and all word/natural/fixedness clauses. The two-letter Spin word is derived
by KWORD. The regular lifts are then constructed through the exact dual
central-kernel square and the uniform UIT-S6 fixed-point lifting law.
No injectivity of jSpin, complete centre dictionary, rationality of geometric
Spin words, component label, selftwist or packet outcome is assumed or proved.
Actual dual regular-embedding/model applicability remains explicit. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
open Module
namespace Feit.OddDOriginalY0RegularLiftDiscrepanciesR69
open OddDOriginalY0DualComponentWordsR69

theorem original_y0_regular_lift_discrepancies
    {K V C H : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Ring C] [Algebra K C] [Group H]
    (s c : ℕ) (first : Fin (2 * s ^ 2)) (B : Basis (Index s c) K V)
    (Q : QuadraticForm K V) (hQ : ∀ v, Q v = ∑ i, (B.repr v i) ^ 2)
    (iota : V →ₗ[K] C) (hiota : Function.Injective iota)
    (hSquare : ∀ i, iota (B i) * iota (B i) = 1)
    (hAnti : ∀ i j, i ≠ j → iota (B i) * iota (B j) = -(iota (B j) * iota (B i)))
    (cliff : H →* C) (hCliff : Function.Injective cliff)
    (SO : Subgroup (V ≃ₗ[K] V))
    (hSO : ∀ e : V ≃ₗ[K] V,
      e ∈ SO ↔ (∀ v, Q (e v) = Q v) ∧ LinearMap.det e.toLinearMap = 1)
    (natural : H →* SO) (hOnto : Function.Surjective natural)
    (hNatural : ∀ h v, iota ((natural h).val v) = cliff h * iota v * cliff h⁻¹)
    (reflection : Index s c → V ≃ₗ[K] V)
    (hReflection : ∀ i j, reflection i (B j) =
      ((-1 : K) ^ (if i = j then 1 else 0)) • B j)
    (hEvenWord : ∀ word : List (Index s c), ∀ h : H, Even word.length →
      cliff h = (word.map (fun i => iota (B i))).prod →
      (natural h).val = (word.map reflection).prod)
    (z omega : Subgroup.center H) (hScalar : cliff (z : H) = -1)
    (bPrime Tminus Tplus : H) (R : Fin c → H)
    (zeta : K) (hZeta : IsPrimitiveRoot zeta 8)
    (hPrime : cliff bPrime = iota (B (.inl (first, false))) ^ (c % 2) *
      (List.ofFn (fun j => iota (B (.inr (j, true))))).prod)
    (hMinus : cliff Tminus = (List.ofFn (fun i => iota (B (.inl (i, true))))).prod)
    (hPlus : cliff Tplus = (List.ofFn (fun i => iota (B (.inl (i, false))))).prod)
    (hR : ∀ j, cliff (R j) = algebraMap K C ((zeta + zeta⁻¹)⁻¹) *
      (1 + iota (B (.inr (j, false))) * iota (B (.inr (j, true)))))
    (hVolume : cliff (omega : H) = cliff Tplus * cliff Tminus *
      (List.ofFn (fun j => iota (B (.inr (j, false))) * iota (B (.inr (j, true))))).prod)
    (b : H)
    (hB : cliff b = iota (B (.inl (first, false))) * iota (B (.inl (first, true))))
    (p f : ℕ) [ExpChar K p] (hq : Odd (p ^ f))
    (σ : K →+* K) (hσ : ∀ u, σ u = u ^ (p ^ f))
    (σV : V →ₛₗ[σ] V) (hσB : ∀ i, σV (B i) = B i)
    (FqNat : SO →* SO)
    (hFqNat : ∀ t : SO, ∀ v : V,
      (FqNat t : V ≃ₗ[K] V) (σV v) = σV ((t : V ≃ₗ[K] V) v))
    (tNat : SO)
    (hSPlus : ∀ i, (tNat : V ≃ₗ[K] V) (B (.inl (i, false))) = B (.inl (i, false)))
    (hSMinus : ∀ i, (tNat : V ≃ₗ[K] V) (B (.inl (i, true))) = -B (.inl (i, true)))
    (hSE : ∀ j, (tNat : V ≃ₗ[K] V) (B (.inr (j, false))) = -B (.inr (j, true)))
    (hSJ : ∀ j, (tNat : V ≃ₗ[K] V) (B (.inr (j, true))) = B (.inr (j, false)))
    {D : Type*} [Group D] (pi : SO →* D)
    (hPiMinus : ∀ z : SO, (∀ v : V, (z : V ≃ₗ[K] V) v = -v) → pi z = 1)
    (x : ℕ) :
    let W : SO := blockSwap B Q hQ SO hSO
    let kNat : SO := natural b
    let gNat : SO := natural bPrime * W
    let S : H := Tminus * (List.ofFn R).prod
    let r : ℕ := ((p ^ f - 1) / 2) % 2
    let F0Nat : SO →* SO := (MulAut.conj kNat ^ (s ^ 2 * r)).toMonoidHom.comp FqNat
    let FNat : SO →* SO := (MulAut.conj kNat ^ x).toMonoidHom.comp F0Nat
    let sDual : D := pi tNat
    ∀ (Fdual : D →* D) (hFDual : ∀ t : SO, pi (FNat t) = Fdual (pi t)),
    ∀ {Dtilde : Type*} [Group Dtilde]
      (jSpin : H →* Dtilde) (qDual : Dtilde →* D) (Ftilde : Dtilde →* Dtilde)
      (hqj : qDual.comp jSpin = pi.comp natural)
      (hfixedLift : ∀ h : D, Fdual h = h →
        ∃ hTilde : Dtilde, Ftilde hTilde = hTilde ∧ qDual hTilde = h)
      (hkernelCentral : ∀ v : Dtilde, qDual v = 1 → ∀ t : Dtilde, Commute v t)
      (sTilde : Dtilde) (hqsTilde : qDual sTilde = pi tNat)
      (hFsTilde : Ftilde sTilde = sTilde),
    ∃ gSpin : H, natural gSpin = gNat ∧
      gSpin * Tminus * gSpin⁻¹ = (z : H) ^ c * Tplus ∧
      cliff (gSpin * (List.ofFn R).prod * gSpin⁻¹) =
        algebraMap K C ((-1 : K) ^ c) *
          (List.ofFn (fun j => iota (B (.inr (j, false))) * iota (B (.inr (j, true))))).prod *
          cliff (List.ofFn R).prod ∧
      gSpin * S * gSpin⁻¹ = (z : H) ^ (s ^ 2) * (omega : H) * S ∧
      natural S = tNat ∧ (pi.comp natural) S = sDual ∧
      kNat ^ 2 = 1 ∧ Commute kNat gNat ∧ gNat ^ 2 = kNat ^ c ∧
      FNat kNat = kNat ∧ FNat gNat = gNat ∧
      Commute (pi kNat) sDual ∧ Commute (pi gNat) sDual ∧
      Fdual (pi kNat) = pi kNat ∧ Fdual (pi gNat) = pi gNat ∧
      ∃ kTilde gTilde : Dtilde,
        Ftilde kTilde = kTilde ∧ qDual kTilde = pi kNat ∧
        sTilde⁻¹ * kTilde * sTilde * kTilde⁻¹ = jSpin (z : H) ∧
        qDual (jSpin (z : H)) = 1 ∧ Ftilde (jSpin (z : H)) = jSpin (z : H) ∧
        (∀ t : Dtilde, Commute (jSpin (z : H)) t) ∧
        kTilde * sTilde * kTilde⁻¹ = jSpin (z : H) * sTilde ∧
        Ftilde gTilde = gTilde ∧ qDual gTilde = pi gNat ∧
        sTilde⁻¹ * gTilde * sTilde * gTilde⁻¹ = jSpin ((z : H) ^ (s ^ 2) * (omega : H)) ∧
        qDual (jSpin ((z : H) ^ (s ^ 2) * (omega : H))) = 1 ∧
        Ftilde (jSpin ((z : H) ^ (s ^ 2) * (omega : H))) =
          jSpin ((z : H) ^ (s ^ 2) * (omega : H)) ∧
        (∀ t : Dtilde, Commute (jSpin ((z : H) ^ (s ^ 2) * (omega : H))) t) ∧
        gTilde * sTilde * gTilde⁻¹ =
          jSpin ((z : H) ^ (s ^ 2) * (omega : H)) * sTilde := by
  intro W kNat gNat S r F0Nat FNat sDual Fdual hFDual
    Dtilde instDtilde jSpin qDual Ftilde hqj hfixedLift hkernelCentral
    sTilde hqsTilde hFsTilde
  obtain ⟨gSpin, hgSpin, hgMinus, hgPlanes, hgS, hProjectionNat, hProjection,
      hk2, hkg, hg2, hFk, hFg, hkcentral, hgcentral, hFDk, hFDg⟩ :=
    OddDOriginalY0RationalComponentRepresentativesR69.original_y0_rational_component_representatives
      s c first B Q hQ iota hiota hSquare hAnti cliff hCliff SO hSO natural hOnto
      hNatural reflection hReflection hEvenWord z omega hScalar bPrime Tminus Tplus R
      zeta hZeta hPrime hMinus hPlus hR hVolume b hB p f hq σ hσ σV hσB
      FqNat hFqNat tNat hSPlus hSMinus hSE hSJ pi hPiMinus x Fdual hFDual
  have hkWord : b * S * b⁻¹ = (z : H) * S :=
    (OddDOriginalY0KSpinWordR69.original_two_letter_spin_discrepancy
      s c first B iota cliff hCliff SO natural hNatural reflection hReflection
      hEvenWord z hScalar Tminus R zeta hMinus hR b hB).2.2
  have hqsSpin : qDual sTilde = (pi.comp natural) S :=
    hqsTilde.trans hProjection.symm
  have hKcentral : Commute ((pi.comp natural) b) ((pi.comp natural) S) := by
    rw [hProjection]
    exact hkcentral
  have hGcentral : Commute ((pi.comp natural) gSpin) ((pi.comp natural) S) := by
    rw [hProjection]
    change Commute (pi (natural gSpin)) sDual
    rw [hgSpin]
    exact hgcentral
  have hGfixed : Fdual ((pi.comp natural) gSpin) = (pi.comp natural) gSpin := by
    change Fdual (pi (natural gSpin)) = pi (natural gSpin)
    rw [hgSpin]
    exact hFDg
  obtain ⟨kTilde, hFkTilde, hqkTilde, hdk, hqdk, hFdk, hcdk, hck⟩ :=
    OddDOriginalY0CentralDiscrepancyR69.rational_lift_discrepancy
      (pi.comp natural) jSpin qDual hqj Fdual Ftilde hfixedLift hkernelCentral
      b S (z : H) hkWord hFDk hKcentral sTilde hqsSpin hFsTilde
  obtain ⟨gTilde, hFgTilde, hqgTilde, hdg, hqdg, hFdg, hcdg, hcg⟩ :=
    OddDOriginalY0CentralDiscrepancyR69.rational_lift_discrepancy
      (pi.comp natural) jSpin qDual hqj Fdual Ftilde hfixedLift hkernelCentral
      gSpin S ((z : H) ^ (s ^ 2) * (omega : H)) hgS hGfixed hGcentral
      sTilde hqsSpin hFsTilde
  have hqgTilde' : qDual gTilde = pi gNat := by
    simpa only [MonoidHom.comp_apply, hgSpin] using hqgTilde
  exact ⟨gSpin, hgSpin, hgMinus, hgPlanes, hgS, hProjectionNat, hProjection,
    hk2, hkg, hg2, hFk, hFg, hkcentral, hgcentral, hFDk, hFDg,
    kTilde, gTilde, hFkTilde, hqkTilde, hdk, hqdk, hFdk, hcdk, hck,
    hFgTilde, hqgTilde', hdg, hqdg, hFdg, hcdg, hcg⟩

end Feit.OddDOriginalY0RegularLiftDiscrepanciesR69
