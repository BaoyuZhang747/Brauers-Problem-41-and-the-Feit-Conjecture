import Feit.OddDOriginalRationalKernelLiftR57
import Feit.OddDEqualCuspLabelInvarianceR57
import Feit.OriginalCentralTwistPacketR57
import Mathlib.GroupTheory.Exponent
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Group.Subgroup.Basic

/-! SAME original rational kernel discrepancy, designated SV torus, and
canonical family. The torus is an algebraic-point subgroup, not its finite
rational-point subgroup. GM1.4.12 is used only inside the actual connected
centralizer and for its actual maximally split tori. The original coordinate,
Frobenius, canonical-family and signed-label dictionaries remain explicit.
Neither the initial coordinate conjugator nor its Lang correction is asserted
rational or torus-normalizing. SV5.1 is the precise additional theorem-level
clause; the older fixedness-only criterion is not substituted for it. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalCanonicalTwistR57

private theorem centralizer_power_of_recovery {D : Type*} [Group D]
    (s : D) (b m : ℕ) (hm : (s ^ b) ^ m = s) :
    Subgroup.centralizer ({s ^ b} : Set D) = Subgroup.centralizer ({s} : Set D) := by
  ext x
  simp only [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro hx
    have h : Commute x (s ^ b) := hx
    simpa only [hm] using (h.pow_right m).eq
  · intro hx
    have h : Commute x s := hx
    exact (h.pow_right b).eq

private theorem centralizer_central_mul {D : Type*} [Group D]
    (s z : D) (hz : ∀ x, Commute z x) :
    Subgroup.centralizer ({s * z} : Set D) = Subgroup.centralizer ({s} : Set D) := by
  ext x
  simp only [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro hx
    apply mul_right_cancel (b := z)
    calc
      x * s * z = x * (s * z) := mul_assoc _ _ _
      _ = (s * z) * x := hx
      _ = s * x * z := by rw [mul_assoc, (hz x).eq, ← mul_assoc]
  · intro hx
    have h : Commute x s := hx
    exact (h.mul_right (hz x).symm).eq

private theorem centralizer_conj {D : Type*} [Group D] (s h : D) :
    (Subgroup.centralizer ({s} : Set D)).map (MulAut.conj h).toMonoidHom =
      Subgroup.centralizer ({h * s * h⁻¹} : Set D) := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hc : Commute a s := Subgroup.mem_centralizer_singleton_iff.mp ha
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      (hc.map (MulAut.conj h).toMonoidHom).eq
  · intro hx
    have hc : Commute x ((MulAut.conj h) s) :=
      Subgroup.mem_centralizer_singleton_iff.mp hx
    refine ⟨(MulAut.conj h).symm x, ?_, (MulAut.conj h).apply_symm_apply x⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
      (hc.map (MulAut.conj h).symm.toMonoidHom).eq

private theorem centralizer_map_of_power_conj {D : Type*} [Group D]
    (s h z : D) (b m : ℕ) (hm : (s ^ b) ^ m = s)
    (hz : ∀ x, Commute z x) (he : h * s ^ b * h⁻¹ = s * z) :
    (Subgroup.centralizer ({s} : Set D)).map (MulAut.conj h).toMonoidHom =
      Subgroup.centralizer ({s} : Set D) := by
  calc
    (Subgroup.centralizer ({s} : Set D)).map (MulAut.conj h).toMonoidHom =
        (Subgroup.centralizer ({s ^ b} : Set D)).map (MulAut.conj h).toMonoidHom :=
      congrArg (fun K : Subgroup D => K.map (MulAut.conj h).toMonoidHom)
        (centralizer_power_of_recovery s b m hm).symm
    _ = Subgroup.centralizer ({h * s ^ b * h⁻¹} : Set D) := centralizer_conj (s ^ b) h
    _ = Subgroup.centralizer ({s * z} : Set D) := congrArg (fun x => Subgroup.centralizer ({x} : Set D)) he
    _ = Subgroup.centralizer ({s} : Set D) := centralizer_central_mul s z hz

/-- Adjust the SAME rational lift using the designated maximally split torus.
The common exponent is the actual primal/dual exponent equality of SV2.1. -/
theorem designated_normalizer_adjustment
    {D G : Type*} [Group D] [Group G] (R : Subgroup D) [Finite R]
    (s : R) (b : ℕ) (hcommon : Monoid.exponent R = Monoid.exponent G)
    (hb : Nat.Coprime b (Monoid.exponent G))
    (T : Subgroup D) (isMaxSplit : Subgroup D → Prop) (hT : isMaxSplit T)
    (htransport : ∀ h : D, h ∈ R →
      (Subgroup.centralizer ({(s : D)} : Set D)).map (MulAut.conj h).toMonoidHom =
        Subgroup.centralizer ({(s : D)} : Set D) →
      isMaxSplit (T.map (MulAut.conj h).toMonoidHom))
    (hGM : ∀ T1 T2 : Subgroup D, isMaxSplit T1 → isMaxSplit T2 →
      ∃ c : D, c ∈ R ∧ c ∈ Subgroup.centralizer ({(s : D)} : Set D) ∧
        T1.map (MulAut.conj c).toMonoidHom = T2)
    (h z : D) (hR : h ∈ R) (hz : ∀ x, Commute z x)
    (he : h * (s : D) ^ b * h⁻¹ = (s : D) * z) :
    ∃ c : D, c ∈ R ∧ c ∈ Subgroup.centralizer ({(s : D)} : Set D) ∧
      c * h ∈ R ∧ c * h ∈ Subgroup.normalizer (T : Set D) ∧
      (c * h) * (s : D) ^ b * (c * h)⁻¹ = (s : D) * z ∧
      (Subgroup.centralizer ({(s : D)} : Set D)).map
        (MulAut.conj (c * h)).toMonoidHom = Subgroup.centralizer ({(s : D)} : Set D) ∧
      Subgroup.centralizer ({(s : D) ^ b} : Set D) =
        Subgroup.centralizer ({(s : D)} : Set D) ∧
      Subgroup.centralizer ({(s : D) * z} : Set D) =
        Subgroup.centralizer ({(s : D)} : Set D) := by
  have hbR : Nat.Coprime b (Monoid.exponent R) := by rw [hcommon]; exact hb
  have hbo : Nat.Coprime b (orderOf s) := hbR.of_dvd_right (Monoid.order_dvd_exponent s)
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hbo
  have hmD : ((s : D) ^ b) ^ m = (s : D) := congrArg (fun x : R => (x : D)) hm
  have hC := centralizer_map_of_power_conj (s : D) h z b m hmD hz he
  obtain ⟨c, hcR, hcC, hcT⟩ := hGM (T.map (MulAut.conj h).toMonoidHom) T
    (htransport h hR hC) hT
  have hcomp : (MulAut.conj c).toMonoidHom.comp (MulAut.conj h).toMonoidHom =
      (MulAut.conj (c * h)).toMonoidHom := by
    ext x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  have hnT : c * h ∈ Subgroup.normalizer (T : Set D) := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    rw [Subgroup.map_map, hcomp] at hcT
    exact hcT
  have hcs : Commute c (s : D) := Subgroup.mem_centralizer_singleton_iff.mp hcC
  have hn : (c * h) * (s : D) ^ b * (c * h)⁻¹ = (s : D) * z := by
    calc
      (c * h) * (s : D) ^ b * (c * h)⁻¹ = c * (h * (s : D) ^ b * h⁻¹) * c⁻¹ := by group
      _ = c * ((s : D) * z) * c⁻¹ := by rw [he]
      _ = (s : D) * z := by
        rw [(hcs.mul_right (hz c).symm).eq, mul_inv_cancel_right]
  exact ⟨c, hcR, hcC, R.mul_mem hcR hR, hnT, hn,
    centralizer_map_of_power_conj (s : D) (c * h) z b m hmD hz hn,
    centralizer_power_of_recovery (s : D) b m hmD,
    centralizer_central_mul (s : D) z hz⟩

/-- The original component/Lang argument, regular lift, designated-torus
adjustment and derived equal-cusp label fixation produce the SAME quotient
line twist and the literal restriction-packet stability. No twist, fixed-label
or packet outcome is supplied. -/
theorem original_canonical_twist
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
    (kappa : Z →* ℂˣ) (omega : Z) (tauCoeff : ℂ ≃ₐ[ℚ] ℂ)
    (hcharge : tau = false → (kappa omega : ℂ) = (-1) ^ u * Complex.I ^ (c * y.toNat))
    (hfixed : tauCoeff (kappa omega) = (kappa omega : ℂ))
    (hpower : tauCoeff (kappa omega) = (kappa omega : ℂ) ^ b)
    {Dtilde G : Type*} [Group Dtilde] [Group G] [Finite G]
    (Ftilde : Dtilde →* Dtilde) (q : Dtilde →* D)
    (hfixedLift : ∀ h : D, F h = h →
      ∃ hTilde : Dtilde, Ftilde hTilde = hTilde ∧ q hTilde = h)
    (hkernelCentral : ∀ z : Dtilde, q z = 1 → ∀ t : Dtilde, Commute z t)
    (sTilde : Dtilde) (hqs : q sTilde = s) (hFsTilde : Ftilde sTilde = sTilde)
    (R : Subgroup Dtilde) [Finite R] (hR : ∀ x, x ∈ R ↔ Ftilde x = x)
    (hcommon : Monoid.exponent R = Monoid.exponent G)
    (hcoprime : Nat.Coprime b (Monoid.exponent G))
    (T : Subgroup Dtilde) (hsT : sTilde ∈ T) (hkernelT : q.ker ≤ T)
    (isMaxSplit : Subgroup Dtilde → Prop) (hT : isMaxSplit T)
    (hTtransport : ∀ h : Dtilde, h ∈ R →
      (Subgroup.centralizer ({sTilde} : Set Dtilde)).map (MulAut.conj h).toMonoidHom =
        Subgroup.centralizer ({sTilde} : Set Dtilde) →
      isMaxSplit (T.map (MulAut.conj h).toMonoidHom))
    (hGM : ∀ T1 T2 : Subgroup Dtilde, isMaxSplit T1 → isMaxSplit T2 →
      ∃ cR : Dtilde, cR ∈ R ∧ cR ∈ Subgroup.centralizer ({sTilde} : Set Dtilde) ∧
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
    (hTransport : ∀ n : Dtilde, n ∈ R → n ∈ Subgroup.normalizer (T : Set Dtilde) →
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
    (lineEquiv : ↥(q.ker ⊓ R) ≃* (G ⧸ N →* ℂˣ))
    (character : Dtilde → O × O × J → Irr G)
    (hG : BrauerRealisationInput G) (hN : BrauerRealisationInput N)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hcompat : ∀ z : cyclotomicClosure, (sigma z : ℂ) = tauCoeff (z : ℂ))
    (hroot : ∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma z = z ^ b)
    (hSV : ∀ (sigma0 : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (tau0 : ℂ ≃ₐ[ℚ] ℂ) (r : ℕ),
      (∀ z : cyclotomicClosure, (sigma0 z : ℂ) = tau0 (z : ℂ)) →
      Nat.Coprime r (Monoid.exponent G) →
      (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma0 z = z ^ r) →
      ∀ label, Irr.galoisConjugate hG sigma0 (character sTilde label) =
        character (sTilde ^ r) (coefficientTuple tau0 label))
    (hConjugation : ∀ t v n : Dtilde,
      t ∈ T → v ∈ T → t ∈ R → v ∈ R → n ∈ R →
      n ∈ Subgroup.normalizer (T : Set Dtilde) →
      Subgroup.centralizer ({t} : Set Dtilde) = Subgroup.centralizer ({sTilde} : Set Dtilde) →
      Subgroup.centralizer ({v} : Set Dtilde) = Subgroup.centralizer ({sTilde} : Set Dtilde) →
      n * t * n⁻¹ = v → ∀ label, character v (transport n label) = character t label)
    (hCentral : ∀ z : ↥(q.ker ⊓ R), ∀ label,
      character (sTilde * z) label =
        (character sTilde label).twist ((lineEquiv z).comp (QuotientGroup.mk' N)))
    (rho : Irr G) (hrho : rho = character sTilde (cusp, cusp, staircase)) :
    ∃ nu : G →* ℂˣ, (∀ n : N, nu n = 1) ∧
      Irr.galoisConjugate hG sigma rho = rho.twist nu ∧
      ∀ theta : Irr N,
        Irr.LiesAbove N.subtype (Irr.galoisConjugate hN sigma theta) rho ↔
          Irr.LiesAbove N.subtype theta rho := by
  obtain ⟨g0, hg0, correction, hFh, hconj, hTilde, z,
      hFhTilde, hqhTilde, hzdef, hqz, hFz, hzc, he⟩ :=
    OddDOriginalRationalKernelLiftR57.original_rational_kernel_lift
      F s hFs p hLang k g reflection c u b y tau hk2 hinverts hgcentral
      hcomponentR hcomponentGR hs4 hs2 hb kappa omega tauCoeff hcharge hfixed hpower
      Ftilde q hfixedLift hkernelCentral sTilde hqs hFsTilde
  let sR : R := ⟨sTilde, (hR sTilde).mpr hFsTilde⟩
  obtain ⟨cR, hcR, hcC, hnR, hnT, hn, hnC, hpowC, hcentralC⟩ :=
    designated_normalizer_adjustment R sR b hcommon hcoprime T isMaxSplit hT
      hTtransport hGM hTilde z ((hR hTilde).mpr hFhTilde) hzc he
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
  have hconjChar := hConjugation (sTilde ^ b) (sTilde * z) (cR * hTilde)
    (T.pow_mem hsT b) (T.mul_mem hsT (hkernelT hqz))
    (R.pow_mem sR.property b) (R.mul_mem sR.property ((hR z).mpr hFz))
    hnR hnT hpowC hcentralC hn (cusp, cusp, staircase)
  have hconjFixed : character (sTilde * z) (cusp, cusp, staircase) =
      character (sTilde ^ b) (cusp, cusp, staircase) := by
    simpa only [hlabel] using hconjChar
  let zR : ↥(q.ker ⊓ R) := ⟨z, hqz, (hR z).mpr hFz⟩
  let nu : G →* ℂˣ := (lineEquiv zR).comp (QuotientGroup.mk' N)
  have hnu : ∀ n : N, nu n = 1 := by
    intro n
    change lineEquiv zR ((n : G) : G ⧸ N) = 1
    rw [(QuotientGroup.eq_one_iff (n : G)).mpr n.property, map_one]
  have htwist : Irr.galoisConjugate hG sigma rho = rho.twist nu := by
    rw [hrho]
    exact (hSV sigma tauCoeff b hcompat hcoprime hroot (cusp, cusp, staircase)).trans
      ((congrArg (character (sTilde ^ b)) hcoeff).trans
        (hconjFixed.symm.trans (hCentral zR (cusp, cusp, staircase))))
  exact ⟨nu, hnu, htwist,
    fun theta => OriginalCentralTwistPacketR57.liesAbove_iff N hG hN sigma rho nu hnu htwist theta⟩

end Feit.OddDOriginalCanonicalTwistR57
