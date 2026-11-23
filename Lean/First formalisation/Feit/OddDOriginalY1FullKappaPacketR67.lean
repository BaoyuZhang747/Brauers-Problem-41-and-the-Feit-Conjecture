import Feit.OddDOriginalY1NaturalInverterR67
import Feit.OddDOriginalCentralCharacterTwistsR57
import Mathlib.Tactic.Group
import Mathlib.Tactic.Order

/-! Full central-character-fixed packet preservation for the SAME prescribed
character in the original nonexceptional exchanged equal-cusp branch.
The literal natural inverter is derived by its passed original constructor.
Its power-conjugator is lifted through the SAME regular-dual cover and then
adjusted to the actual designated torus before canonical label comparison.

The hF law is written after the injective natural SO-to-linear coercion, so
the caller uses the parent's literal swap without accessing its private
determinant proof. All original basis/cover/selected-lift/torus/Jordan and
q-squared label applicability remains explicit. No selected rational inverter,
charge evaluation, fixed label, quotient twist or packet is supplied.
This excludes c=0 and odd-c/tau=false, and makes no beta-field equality claim. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalY1FullKappaPacketR67
open scoped BigOperators
open Module OddDOriginalY1NaturalInverterR67

/-- Preserve the literal restriction packet of the SAME rho under every
coefficient automorphism fixing the central character of the prescribed chi.
The final conjunct uses the original LiesAbove witness for that very chi. -/
theorem original_full_kappa_packet
    {K : Type*} [Field K] (p f : ℕ) [ExpChar K p]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 8) (hq : Odd (p ^ f))
    (s c : ℕ) (first : Fin (2 * s ^ 2)) (hc : 0 < c)
    {V : Type*} [AddCommGroup V] [Module K V]
    (B : Basis (Index s c) K V) (Q : QuadraticForm K V)
    (hQ : ∀ v, Q v = ∑ i, (B.repr v i) ^ 2)
    (hPermQ : ∀ e : Equiv.Perm (Index s c), ∀ v, Q (B.equiv B e v) = Q v)
    (SO : Subgroup (V ≃ₗ[K] V))
    (hSO : ∀ e : V ≃ₗ[K] V,
      e ∈ SO ↔ (∀ v, Q (e v) = Q v) ∧ LinearMap.det e.toLinearMap = 1)
    (reflection : Index s c → V ≃ₗ[K] V)
    (hReflection : ∀ i j, reflection i (B j) =
      ((-1 : K) ^ (if i = j then 1 else 0)) • B j)
    {A : Type*} [Ring A] [Algebra K A] (iota : V →ₗ[K] A)
    (hIota : Function.Injective iota)
    (hSquare : ∀ i, iota (B i) * iota (B i) = 1)
    (hAnti : ∀ i j, i ≠ j → iota (B i) * iota (B j) = -(iota (B j) * iota (B i)))
    {H : Type*} [Group H] (cliff : H →* A) (hCliff : Function.Injective cliff)
    (zDual : Subgroup.center H) (hScalar : cliff (zDual : H) = -1)
    (natCover : H →* SO)
    (hNatural : ∀ b : H, ∀ v : V,
      iota ((natCover b : V ≃ₗ[K] V) v) = cliff b * iota v * cliff (b⁻¹))
    (hEvenWord : ∀ word : List (Index s c), ∀ b : H, Even word.length →
      cliff b = (word.map (fun i => iota (B i))).prod →
      (natCover b : V ≃ₗ[K] V) = (word.map reflection).prod)
    (b T bPrime : H) (R : Fin c → H)
    (hB : cliff b = iota (B (.inl (first, false))) * iota (B (.inl (first, true))))
    (hT : cliff T = (List.ofFn (fun i => iota (B (.inl (i, true))))).prod)
    (hPrime : cliff bPrime = iota (B (.inl (first, false))) ^ (c % 2) *
      (List.ofFn (fun j => iota (B (.inr (j, true))))).prod)
    (hFactor : ∀ j, cliff (R j) = algebraMap K A ((ζ + ζ⁻¹)⁻¹) *
      (1 + iota (B (.inr (j, false))) * iota (B (.inr (j, true)))))
    (FqSpin : H →* H) (Phi : A →+* A)
    (hPhiScalar : ∀ u : K, Phi (algebraMap K A u) = algebraMap K A (u ^ (p ^ f)))
    (hPhiBasis : ∀ i, Phi (iota (B i)) = iota (B i))
    (hCliffF : ∀ u, cliff (FqSpin u) = Phi (cliff u))
    (σ : K →+* K) (hσ : ∀ u, σ u = u ^ (p ^ f))
    (σV : V →ₛₗ[σ] V) (hσB : ∀ i, σV (B i) = B i)
    (FqNat : SO →* SO)
    (hFqNat : ∀ t : SO, ∀ v : V,
      (FqNat t : V ≃ₗ[K] V) (σV v) = σV ((t : V ≃ₗ[K] V) v))
    (hCoverF : ∀ u, natCover (FqSpin u) = FqNat (natCover u))
    (tNat : SO)
    (hS : natCover (T * (List.ofFn R).prod) = tNat)
    (hSPlus : ∀ i, (tNat : V ≃ₗ[K] V) (B (.inl (i, false))) = B (.inl (i, false)))
    (hSMinus : ∀ i, (tNat : V ≃ₗ[K] V) (B (.inl (i, true))) = -B (.inl (i, true)))
    (hSE : ∀ j, (tNat : V ≃ₗ[K] V) (B (.inr (j, false))) = -B (.inr (j, true)))
    (hSJ : ∀ j, (tNat : V ≃ₗ[K] V) (B (.inr (j, true))) = B (.inr (j, false)))
    {D : Type*} [Group D] (pi : SO →* D)
    (hPiMinus : ∀ z : SO, (∀ v : V, (z : V ≃ₗ[K] V) v = -v) → pi z = 1)
    (sDual : D) (hParameter : pi tNat = sDual)
    (x : ℕ) (tau : Bool) (hCuspidal : tau.toNat % 2 = (s + c) % 2)
    (hcase : c % 2 = 0 ∨ tau = true)
    (F0Nat FNat : SO →* SO) (F : D →* D)
    (hs4 : sDual ^ 4 = 1)
    {Dtilde G : Type*} [Group Dtilde] [Group G] [Finite G]
    (Ftilde : Dtilde →* Dtilde) (q : Dtilde →* D)
    (hfixedLift : ∀ h : D, F h = h →
      ∃ hTilde : Dtilde, Ftilde hTilde = hTilde ∧ q hTilde = h)
    (hkernelCentral : ∀ z : Dtilde, q z = 1 → ∀ t : Dtilde, Commute z t)
    (sTilde : Dtilde) (hqs : q sTilde = sDual) (hFsTilde : Ftilde sTilde = sTilde)
    (Rdual : Subgroup Dtilde) [Finite Rdual] (hRdual : ∀ x, x ∈ Rdual ↔ Ftilde x = x)
    (hcommon : Monoid.exponent Rdual = Monoid.exponent G)
    (Tdual : Subgroup Dtilde) (hsT : sTilde ∈ Tdual) (hkernelT : q.ker ≤ Tdual)
    (isMaxSplit : Subgroup Dtilde → Prop) (hTdual : isMaxSplit Tdual)
    (hTtransport : ∀ h : Dtilde, h ∈ Rdual →
      (Subgroup.centralizer ({sTilde} : Set Dtilde)).map (MulAut.conj h).toMonoidHom =
        Subgroup.centralizer ({sTilde} : Set Dtilde) →
      isMaxSplit (Tdual.map (MulAut.conj h).toMonoidHom))
    (hGM : ∀ T1 T2 : Subgroup Dtilde, isMaxSplit T1 → isMaxSplit T2 →
      ∃ cR : Dtilde, cR ∈ Rdual ∧ cR ∈ Subgroup.centralizer ({sTilde} : Set Dtilde) ∧
        T1.map (MulAut.conj cR).toMonoidHom = T2)
    {O J HO HJ : Type*} [Group HO] [Group HJ] [Finite HJ]
    (orthogonal : O → Irr HO) (typeA : J → Irr HJ)
    (hOrthogonal : Function.Injective orthogonal) (hTypeA : Function.Injective typeA)
    (graph : O → O) (graphGroup : MulAut HO)
    (hGraph : ∀ v x, orthogonal (graph v) x = orthogonal v (graphGroup x))
    (dual : J → J) (hDual : ∀ j x, typeA (dual j) x = typeA j x⁻¹)
    (cusp : O) (staircase : J)
    (hCuspGraph : ∀ x, orthogonal cusp (graphGroup x) = orthogonal cusp x)
    (hCuspRat : ∀ x, ∃ a : ℚ, orthogonal cusp x = (a : ℂ))
    (hStaircaseRat : ∀ x, ∃ a : ℚ, typeA staircase x = (a : ℂ))
    (coefficientO : (ℂ ≃ₐ[ℚ] ℂ) → O → O)
    (coefficientJ : (ℂ ≃ₐ[ℚ] ℂ) → J → J)
    (coefficientTuple : (ℂ ≃ₐ[ℚ] ℂ) → O × O × J → O × O × J)
    (hCoefficientO : ∀ t v x, orthogonal (coefficientO t v) x = t (orthogonal v x))
    (hCoefficientJ : ∀ t j x, typeA (coefficientJ t j) x = t (typeA j x))
    (hCoefficientTuple : ∀ t (v w : O) (j : J),
      coefficientTuple t (v, w, j) = (coefficientO t v, coefficientO t w, coefficientJ t j))
    (transport : Dtilde → O × O × J → O × O × J)
    (hTransport : ∀ n : Dtilde, n ∈ Rdual → n ∈ Subgroup.normalizer (Tdual : Set Dtilde) →
      (Subgroup.centralizer ({sTilde} : Set Dtilde)).map (MulAut.conj n).toMonoidHom =
        Subgroup.centralizer ({sTilde} : Set Dtilde) →
      ∃ swap leftGraph rightGraph dualFlag : Bool, ∀ t : O × O × J,
        transport n t =
          (if leftGraph then graph (if swap then t.2.1 else t.1)
            else (if swap then t.2.1 else t.1),
           if rightGraph then graph (if swap then t.1 else t.2.1)
            else (if swap then t.1 else t.2.1),
           if dualFlag then dual t.2.2 else t.2.2))
    (N : Subgroup G) [N.Normal]
    (lineEquiv : ↥(q.ker ⊓ Rdual) ≃* (G ⧸ N →* ℂˣ))
    (character : Dtilde → O × O × J → Irr G)
    (hG : BrauerRealisationInput G) (hN : BrauerRealisationInput N)
    (chi : Irr N) (z0 omega : Subgroup.center N)
    (hz02 : z0 ^ 2 = 1) (hz0ne : z0 ≠ 1)
    (hcomplex : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ tauCoeff : ℂ ≃ₐ[ℚ] ℂ,
        ∀ z : cyclotomicClosure, (sigma z : ℂ) = tauCoeff (z : ℂ))
    (hSV : ∀ (sigma0 : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (tau0 : ℂ ≃ₐ[ℚ] ℂ) (r : ℕ),
      (∀ z : cyclotomicClosure, (sigma0 z : ℂ) = tau0 (z : ℂ)) →
      Nat.Coprime r (Monoid.exponent G) →
      (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma0 z = z ^ r) →
      ∀ label, Irr.galoisConjugate hG sigma0 (character sTilde label) =
        character (sTilde ^ r) (coefficientTuple tau0 label))
    (hConjugation : ∀ t v n : Dtilde,
      t ∈ Tdual → v ∈ Tdual → t ∈ Rdual → v ∈ Rdual → n ∈ Rdual →
      n ∈ Subgroup.normalizer (Tdual : Set Dtilde) →
      Subgroup.centralizer ({t} : Set Dtilde) = Subgroup.centralizer ({sTilde} : Set Dtilde) →
      Subgroup.centralizer ({v} : Set Dtilde) = Subgroup.centralizer ({sTilde} : Set Dtilde) →
      n * t * n⁻¹ = v → ∀ label, character v (transport n label) = character t label)
    (hCentral : ∀ z : ↥(q.ker ⊓ Rdual), ∀ label,
      character (sTilde * z) label =
        (character sTilde label).twist ((lineEquiv z).comp (QuotientGroup.mk' N)))
    (rho : Irr G) (hrho : rho = character sTilde (cusp, cusp, staircase))
    (hchi : Irr.LiesAbove N.subtype chi rho) :
    let P := reflection (.inl (first, false))
    let W : V ≃ₗ[K] V := B.equiv B (Equiv.sumCongr
      (Equiv.prodCongrRight (fun _ : Fin (2 * s ^ 2) => Equiv.swap false true))
      (Equiv.refl _))
    let k := natCover b
    let h := natCover bPrime
    let g : V ≃ₗ[K] V := (h : V ≃ₗ[K] V) * W
    let r := ((p ^ f - 1) / 2) % 2
    ∀ (hF0 : ∀ z : SO, (F0Nat z : V ≃ₗ[K] V) =
        (P ^ tau.toNat * (k : V ≃ₗ[K] V) ^ (s ^ 2 * r)) *
          (FqNat z : V ≃ₗ[K] V) *
          (P ^ tau.toNat * (k : V ≃ₗ[K] V) ^ (s ^ 2 * r))⁻¹)
      (hF : ∀ z : SO, (FNat z : V ≃ₗ[K] V) =
        ((k : V ≃ₗ[K] V) ^ x * g) * (F0Nat z : V ≃ₗ[K] V) *
          ((k : V ≃ₗ[K] V) ^ x * g)⁻¹)
      (hFDual : ∀ z, pi (FNat z) = F (pi z))
      (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (hfix : ∀ z : Subgroup.center N,
        sigma (LinearCharacterGalois.closure chi.realization.centralCharacter z :
          cyclotomicClosure) =
          (LinearCharacterGalois.closure chi.realization.centralCharacter z :
            cyclotomicClosure)),
      ∃ nu : G →* ℂˣ, (∀ n : N, nu n = 1) ∧
        Irr.galoisConjugate hG sigma rho = rho.twist nu ∧
        (∀ psi : Irr N,
          Irr.LiesAbove N.subtype (Irr.galoisConjugate hN sigma psi) rho ↔
            Irr.LiesAbove N.subtype psi rho) ∧
        Irr.LiesAbove N.subtype (Irr.galoisConjugate hN sigma chi) rho := by
  intro P W k h g r hF0 hF hFDual sigma hfix
  obtain ⟨inverter, hFInv, hInv⟩ :=
    OddDOriginalY1NaturalInverterR67.original_y1_natural_rational_inverter
      p f ζ hζ hq s c first hc B Q hQ hPermQ SO hSO reflection hReflection
      iota hIota hSquare hAnti cliff hCliff zDual hScalar natCover hNatural
      hEvenWord b T bPrime R hB hT hPrime hFactor FqSpin Phi hPhiScalar
      hPhiBasis hCliffF σ hσ σV hσB FqNat hFqNat hCoverF tNat hS
      hSPlus hSMinus hSE hSJ pi hPiMinus sDual hParameter x tau hCuspidal
      hcase F0Nat FNat F hF0 (fun z => Subtype.ext (hF z)) hFDual
  obtain ⟨tauCoeff, hcompat⟩ := hcomplex sigma
  obtain ⟨bCoeff, hb, hcoprime, hroot, hanchor, hpower⟩ :=
    OddDOriginalCentralCharacterTwistsR57.central_character_power_data
      N chi z0 omega hz02 hz0ne sigma tauCoeff hcompat hfix
  have hconjugator : ∃ a : D, F a = a ∧ a * sDual ^ bCoeff * a⁻¹ = sDual := by
    have hb2 : bCoeff % 2 = 1 := Nat.odd_iff.mp hb
    have hb4 : bCoeff % 4 = 1 ∨ bCoeff % 4 = 3 := by
      have := Nat.mod_lt bCoeff (by decide : 0 < 4)
      omega
    rcases hb4 with hb1 | hb3
    · have hsb : sDual ^ bCoeff = sDual := by
        rw [pow_eq_pow_mod bCoeff hs4, hb1, pow_one]
      exact ⟨1, map_one F, by simp [hsb]⟩
    · have hs3 : sDual ^ 3 = sDual⁻¹ := by
        calc
          sDual ^ 3 = sDual ^ 4 * sDual⁻¹ := by group
          _ = sDual⁻¹ := by rw [hs4, one_mul]
      have hsb : sDual ^ bCoeff = sDual⁻¹ := by
        rw [pow_eq_pow_mod bCoeff hs4, hb3, hs3]
      refine ⟨inverter, hFInv, ?_⟩
      rw [hsb]
      have he := congrArg (fun z : D => z⁻¹) hInv
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using he
  obtain ⟨a, hFa, ha⟩ := hconjugator
  obtain ⟨hTilde, z, hFhTilde, hqhTilde, hzdef, hqz, hFz, hzc, he⟩ :=
    OddDOriginalRationalKernelLiftR57.lifted_kernel_difference
      F Ftilde q hfixedLift hkernelCentral sDual sTilde bCoeff hqs hFsTilde a hFa ha
  let sR : Rdual := ⟨sTilde, (hRdual sTilde).mpr hFsTilde⟩
  obtain ⟨cR, hcR, hcC, hnR, hnT, hn, hnC, hpowC, hcentralC⟩ :=
    OddDOriginalCanonicalTwistR57.designated_normalizer_adjustment Rdual sR bCoeff hcommon hcoprime Tdual isMaxSplit hTdual
      hTtransport hGM hTilde z ((hRdual hTilde).mpr hFhTilde) hzc he
  have hcoeff : coefficientTuple tauCoeff (cusp, cusp, staircase) =
      (cusp, cusp, staircase) :=
    OddDEqualCuspLabelInvarianceR57.tuple_coefficient_fixed orthogonal typeA
      hOrthogonal hTypeA tauCoeff (coefficientO tauCoeff) (coefficientJ tauCoeff)
      (hCoefficientO tauCoeff) (hCoefficientJ tauCoeff) (coefficientTuple tauCoeff)
      (hCoefficientTuple tauCoeff) cusp staircase hCuspRat hStaircaseRat
  obtain ⟨swap, leftGraph, rightGraph, dualFlag, hformula⟩ :=
    hTransport (cR * hTilde) hnR hnT hnC
  have hlabel : transport (cR * hTilde) (cusp, cusp, staircase) =
      (cusp, cusp, staircase) := by
    rw [hformula]
    exact OddDEqualCuspLabelInvarianceR57.tuple_transport_fixed orthogonal typeA
      hOrthogonal hTypeA graph graphGroup hGraph dual hDual cusp staircase
      hCuspGraph hStaircaseRat swap leftGraph rightGraph dualFlag
  have hconjChar := hConjugation (sTilde ^ bCoeff) (sTilde * z) (cR * hTilde)
    (Tdual.pow_mem hsT bCoeff) (Tdual.mul_mem hsT (hkernelT hqz))
    (Rdual.pow_mem sR.property bCoeff) (Rdual.mul_mem sR.property ((hRdual z).mpr hFz))
    hnR hnT hpowC hcentralC hn (cusp, cusp, staircase)
  have hconjFixed : character (sTilde * z) (cusp, cusp, staircase) =
      character (sTilde ^ bCoeff) (cusp, cusp, staircase) := by
    simpa only [hlabel] using hconjChar
  let zR : ↥(q.ker ⊓ Rdual) := ⟨z, hqz, (hRdual z).mpr hFz⟩
  let nu : G →* ℂˣ := (lineEquiv zR).comp (QuotientGroup.mk' N)
  have hnu : ∀ n : N, nu n = 1 := by
    intro n
    change lineEquiv zR ((n : G) : G ⧸ N) = 1
    rw [(QuotientGroup.eq_one_iff (n : G)).mpr n.property, map_one]
  have htwist : Irr.galoisConjugate hG sigma rho = rho.twist nu := by
    rw [hrho]
    exact (hSV sigma tauCoeff bCoeff hcompat hcoprime hroot (cusp, cusp, staircase)).trans
      ((congrArg (character (sTilde ^ bCoeff)) hcoeff).trans
        (hconjFixed.symm.trans (hCentral zR (cusp, cusp, staircase))))
  have hpacket : ∀ psi : Irr N,
      Irr.LiesAbove N.subtype (Irr.galoisConjugate hN sigma psi) rho ↔
        Irr.LiesAbove N.subtype psi rho :=
    fun psi => OriginalCentralTwistPacketR57.liesAbove_iff
      N hG hN sigma rho nu hnu htwist psi
  exact ⟨nu, hnu, htwist, hpacket, (hpacket chi).mpr hchi⟩

end Feit.OddDOriginalY1FullKappaPacketR67
