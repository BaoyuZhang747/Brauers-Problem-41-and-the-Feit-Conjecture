import Feit.CentralCharacter
import Feit.OddDOriginalCanonicalTwistR57
import Feit.TorusFourierCoefficientFieldR3
import Feit.LinearCharacterGalois

/-! The actual central character of the SAME constituent supplies the anchor
condition. A nontrivial original central involution forces an even ambient
exponent; the retained root-power theorem chooses one coprime coefficient
exponent. No odd exponent, anchor fixedness, or root-power outcome is supplied.
The complex extension/restriction dictionary and the original canonical,
torus, Lang and character-model applicability remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalCentralCharacterTwistsR57

/-- Derive all coefficient-exponent and anchor evaluations from the SAME
central character and its literal two subgroup inclusions. -/
theorem central_character_power_data
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) (chi : Irr N)
    (z0 omega : Subgroup.center N) (hz02 : z0 ^ 2 = 1) (hz0ne : z0 ≠ 1)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (tauCoeff : ℂ ≃ₐ[ℚ] ℂ)
    (hcompat : ∀ z : cyclotomicClosure, (sigma z : ℂ) = tauCoeff (z : ℂ))
    (hfix : ∀ z : Subgroup.center N,
      sigma (LinearCharacterGalois.closure chi.realization.centralCharacter z :
        cyclotomicClosure) =
        (LinearCharacterGalois.closure chi.realization.centralCharacter z :
          cyclotomicClosure)) :
    ∃ b : ℕ, Odd b ∧ Nat.Coprime b (Monoid.exponent G) ∧
      (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma z = z ^ b) ∧
      tauCoeff (chi.realization.centralCharacter omega) =
        (chi.realization.centralCharacter omega : ℂ) ∧
      tauCoeff (chi.realization.centralCharacter omega) =
        (chi.realization.centralCharacter omega : ℂ) ^ b := by
  have hpos : 0 < Monoid.exponent G := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  obtain ⟨b, hlt, hcoprime, hpower⟩ :=
    TorusFourierCoefficientFieldR3.exists_root_power_action hpos
      (Complex.isPrimitiveRoot_exp (Monoid.exponent G) hpos.ne') tauCoeff
  let zG : G := ((z0 : N) : G)
  have hzG2 : zG ^ 2 = 1 :=
    congrArg (fun z : Subgroup.center N => ((z : N) : G)) hz02
  have hzGne : zG ≠ 1 := by
    intro h
    apply hz0ne
    apply Subtype.ext
    apply Subtype.ext
    exact h
  have hzOrder : orderOf zG = 2 := orderOf_eq_prime hzG2 hzGne
  have htwo : 2 ∣ Monoid.exponent G := by
    simpa only [hzOrder] using Monoid.order_dvd_exponent zG
  have hb : Odd b := (hcoprime.of_dvd_right htwo).odd_of_right
  have hroot : ∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma z = z ^ b := by
    intro z hz
    apply Subtype.ext
    change (sigma z : ℂ) = (z : ℂ) ^ b
    rw [hcompat]
    exact hpower (z : ℂ) (congrArg (fun x : cyclotomicClosure => (x : ℂ)) hz)
  have homega : omega ^ Monoid.exponent G = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    exact Monoid.pow_exponent_eq_one ((omega : N) : G)
  have hvalue : (chi.realization.centralCharacter omega : ℂ) ^ Monoid.exponent G = 1 := by
    simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun z : Subgroup.center N => (chi.realization.centralCharacter z : ℂ)) homega
  have hfixed := congrArg (fun z : cyclotomicClosure => (z : ℂ)) (hfix omega)
  rw [hcompat] at hfixed
  have hanchor : tauCoeff (chi.realization.centralCharacter omega) =
      (chi.realization.centralCharacter omega : ℂ) := by
    simpa only [LinearCharacterGalois.closure_coe] using hfixed
  exact ⟨b, hb, hcoprime, hroot, hanchor, hpower _ hvalue⟩

/-- The exact all-central-values-fixed implication consumed by the original
BetaAnchorMatched caller, with SAME chi, N and rho throughout. -/
theorem original_central_character_twists
    {G D A : Type*} [Group G] [Finite G] [Group D] [Group A]
    (N : Subgroup G) [N.Normal] (chi : Irr N)
    (z0 omega : Subgroup.center N) (hz02 : z0 ^ 2 = 1) (hz0ne : z0 ≠ 1)
    (F : D →* D) (s : D) (hFs : F s = s)
    (p : Subgroup.centralizer ({s} : Set D) →* A)
    (hLang : ∀ d : p.ker, ∃ correction : p.ker,
      ((correction : Subgroup.centralizer ({s} : Set D)) : D)⁻¹ *
          F ((correction : Subgroup.centralizer ({s} : Set D)) : D) =
        ((d : Subgroup.centralizer ({s} : Set D)) : D))
    (k : A) (g reflection : D) (c u : ℕ) (y tau : Bool)
    (hk2 : k ^ 2 = 1)
    (hinverts : 0 < c → reflection * s * reflection⁻¹ = s⁻¹)
    (hgcentral : Commute g s)
    (hcomponentR : ∀ d : Subgroup.centralizer ({s} : Set D),
      (d : D) = F reflection * reflection⁻¹ → p d = k ^ (c * y.toNat))
    (hcomponentGR : ∀ d : Subgroup.centralizer ({s} : Set D),
      (d : D) = F (g * reflection) * (g * reflection)⁻¹ →
        p d = k ^ (tau.toNat + c * y.toNat))
    (hs4 : s ^ 4 = 1) (hs2 : c = 0 → s ^ 2 = 1)
    (hcharge : tau = false → (chi.realization.centralCharacter omega : ℂ) =
      (-1) ^ u * Complex.I ^ (c * y.toNat))
    {Dtilde : Type*} [Group Dtilde]
    (Ftilde : Dtilde →* Dtilde) (q : Dtilde →* D)
    (hfixedLift : ∀ h : D, F h = h →
      ∃ hTilde : Dtilde, Ftilde hTilde = hTilde ∧ q hTilde = h)
    (hkernelCentral : ∀ z : Dtilde, q z = 1 → ∀ t : Dtilde, Commute z t)
    (sTilde : Dtilde) (hqs : q sTilde = s) (hFsTilde : Ftilde sTilde = sTilde)
    (R : Subgroup Dtilde) [Finite R] (hR : ∀ x, x ∈ R ↔ Ftilde x = x)
    (hcommon : Monoid.exponent R = Monoid.exponent G)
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
    (lineEquiv : ↥(q.ker ⊓ R) ≃* (G ⧸ N →* ℂˣ))
    (character : Dtilde → O × O × J → Irr G)
    (hG : BrauerRealisationInput G) (hN : BrauerRealisationInput N)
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
      t ∈ T → v ∈ T → t ∈ R → v ∈ R → n ∈ R →
      n ∈ Subgroup.normalizer (T : Set Dtilde) →
      Subgroup.centralizer ({t} : Set Dtilde) = Subgroup.centralizer ({sTilde} : Set Dtilde) →
      Subgroup.centralizer ({v} : Set Dtilde) = Subgroup.centralizer ({sTilde} : Set Dtilde) →
      n * t * n⁻¹ = v → ∀ label, character v (transport n label) = character t label)
    (hCentral : ∀ z : ↥(q.ker ⊓ R), ∀ label,
      character (sTilde * z) label =
        (character sTilde label).twist ((lineEquiv z).comp (QuotientGroup.mk' N)))
    (rho : Irr G) (hrho : rho = character sTilde (cusp, cusp, staircase)) :
    ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ z : Subgroup.center N,
        sigma (LinearCharacterGalois.closure chi.realization.centralCharacter z :
          cyclotomicClosure) =
          (LinearCharacterGalois.closure chi.realization.centralCharacter z :
            cyclotomicClosure)) →
      ∃ nu : G →* ℂˣ, (∀ n : N, nu n = 1) ∧
        Irr.galoisConjugate hG sigma rho = rho.twist nu := by
  intro sigma hfix
  obtain ⟨tauCoeff, hcompat⟩ := hcomplex sigma
  obtain ⟨b, hb, hcoprime, hroot, hfixed, hpower⟩ :=
    central_character_power_data N chi z0 omega hz02 hz0ne sigma tauCoeff hcompat hfix
  obtain ⟨nu, hnu, htwist, hpacket⟩ :=
    OddDOriginalCanonicalTwistR57.original_canonical_twist
      F s hFs p hLang k g reflection c u b y tau hk2 hinverts hgcentral
      hcomponentR hcomponentGR hs4 hs2 hb chi.realization.centralCharacter omega
      tauCoeff hcharge hfixed hpower Ftilde q hfixedLift hkernelCentral
      sTilde hqs hFsTilde R hR hcommon hcoprime T hsT hkernelT isMaxSplit hT hTtransport hGM
      orthogonal typeA hOrthogonal hTypeA graph graphGroup hGraph dual hDual cusp staircase
      hCuspGraph hCuspRat hStaircaseRat coefficientO coefficientJ coefficientTuple
      hCoefficientO hCoefficientJ hCoefficientTuple transport hTransport N lineEquiv character
      hG hN sigma hcompat hroot hSV hConjugation hCentral rho hrho
  exact ⟨nu, hnu, htwist⟩

end Feit.OddDOriginalCentralCharacterTwistsR57
