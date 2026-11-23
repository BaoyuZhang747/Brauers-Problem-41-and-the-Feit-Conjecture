import Feit.B3FaithfulProductLineR43
import Feit.B3FixedTorusLangLiftsR43
import Feit.CyclicNormMatchingTheorem
import Feit.CentralizerScalar
import Feit.OrdinaryFixedRealizationR2

/-! The faithful B3 original lower construction, fixed-torus Lang lifts and
the same upper realization are joined here. The precise original Spin-factor,
torus/Frobenius and full-centralizer dictionaries remain explicit. In particular,
the scalar agreement is derived from X(z)=-X(1), rather than supplied as a
matched-pair premise. No finite torus norm or lower character is assumed. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3FaithfulOriginalMatchingR43
open scoped MatrixGroups
open B3FaithfulProductLineR43 E6CyclicSubgroupR38
open FiniteTorusNormR3 FiniteTorusCharacterFourierR3

variable {A F K : Type*} [Group A] [Field F] [Field K]
  (N : Subgroup A) (j : SL(2, K) × SL(2, F) →* A)

theorem product_proper (hN : ∀ x, j x ∈ N)
    (hnoncomm : ¬ IsMulCommutative N) (d : Kˣ) :
    (productMap j d).range < N := by
  have hle : (productMap j d).range ≤ N := by
    rintro _ ⟨x, rfl⟩
    exact hN _
  apply lt_of_le_of_ne hle
  intro he
  apply hnoncomm
  refine ⟨⟨fun x y => ?_⟩⟩
  have hx : (x : A) ∈ (productMap j d).range := by rw [he]; exact x.property
  have hy : (y : A) ∈ (productMap j d).range := by rw [he]; exact y.property
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  apply Subtype.ext
  change (x : A) * y = (y : A) * x
  rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm' a b]

theorem centralizes_product (g : A)
    (hdiag : ∀ t : Kˣ, Commute g (j (diagonalHom t, 1)))
    (hupper : ∀ u : Multiplicative F,
      Commute g (j (1, SL2BruhatCoordinatesR19.upperHom u))) (d : Kˣ) :
    g ∈ Subgroup.centralizer ((productMap j d).range : Set A) := by
  apply Subgroup.mem_centralizer_iff.mpr
  rintro x ⟨y, rfl⟩
  have hs : productMap j d y = j (diagonalHom y.1.val, 1) *
      j (1, SL2BruhatCoordinatesR19.upperHom y.2.val) := by
    rw [← map_mul]
    simp only [Prod.mk_mul_mk, mul_one, one_mul]
    rfl
  rw [hs]
  exact ((hdiag y.1.val).mul_right (hupper y.2.val)).eq.symm

variable [Finite A] [N.Normal]

/-- The full-centralizer scalar character agrees with the actual lower
line on every element, because both take the value -1 on its generator. -/
theorem scalar_from_faithful_sign
    (rho : OrdinaryIrreducibleCharacter N)
    (X : CharacterExtensions N (Irr.ofOrdinary rho))
    (hBrauer : BrauerRealisationInput A)
    (M : Subgroup A) (d : M) (beta : M →* ℂˣ)
    (hC : Subgroup.centralizer (N : Set A) = Subgroup.zpowers ((d : A) ^ 4))
    (hbeta : (beta (d ^ 4) : ℂ) = -1)
    (hX : X ((d : A) ^ 4) = -X 1) :
    ∃ hCM : Subgroup.centralizer (N : Set A) ≤ M,
      ∀ (z : Subgroup.centralizer (N : Set A))
        (v : Fin X.val.realization.degree → cyclotomicClosure),
        (hBrauer.realise X.val.realization).representation (z : A) v =
          (LinearCharacterGalois.closure beta ⟨(z : A), hCM z.property⟩ :
            cyclotomicClosure) • v := by
  classical
  letI := CharacterExtensions.realization_restriction_irreducible
    N (Irr.ofOrdinary rho) X
  let S := X.val.realization.representation
  letI : Nontrivial (Fin X.val.realization.degree → ℂ) :=
    CentralizerScalar.space_nontrivial N S
  have hCM : Subgroup.centralizer (N : Set A) ≤ M := by
    rw [hC]
    exact Subgroup.zpowers_le.mpr (M.pow_mem d.property 4)
  let z0 : Subgroup.centralizer (N : Set A) :=
    ⟨(d : A) ^ 4, by rw [hC]; exact Subgroup.mem_zpowers _⟩
  have hdim : (X.val.realization.degree : ℂ) = X 1 :=
    X.val.realization.character_one.symm.trans (congrFun X.val.realization_character 1)
  have hdim0 : (X.val.realization.degree : ℂ) ≠ 0 := by
    have hn : (Module.finrank ℂ (Fin X.val.realization.degree → ℂ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hn
  have hz0 : (CentralizerScalar.character N S z0 : ℂ) = -1 := by
    rw [← CentralizerScalar.normalized_trace]
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    change X.val.realization.character ((d : A) ^ 4) /
      (X.val.realization.degree : ℂ) = -1
    rw [congrFun X.val.realization_character ((d : A) ^ 4), hX, ← hdim]
    simp [hdim0]
  refine ⟨hCM, ?_⟩
  intro z v
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (show (z : A) ∈ Subgroup.zpowers ((d : A) ^ 4) by rw [← hC]; exact z.property)
  have hez : z0 ^ k = z := Subtype.ext hk
  have hem : (d ^ 4) ^ k = (⟨(z : A), hCM z.property⟩ : M) := Subtype.ext hk
  have hb : beta ⟨(z : A), hCM z.property⟩ = CentralizerScalar.character N S z := by
    apply Units.ext
    rw [← hem, ← hez, map_zpow, map_zpow, Units.val_zpow_eq_zpow_val,
      Units.val_zpow_eq_zpow_val, hbeta, hz0]
  have hs : S z =
      ((LinearCharacterGalois.closure beta ⟨(z : A), hCM z.property⟩ :
        cyclotomicClosure) : ℂ) •
          (1 : Module.End ℂ (Fin X.val.realization.degree → ℂ)) := by
    rw [LinearCharacterGalois.closure_coe, hb]
    exact CentralizerScalar.representation_eq_scalar N S z
  have hr := OrdinaryFixedRealizationR2.scalar X.val.realization hBrauer
    (z : A) (LinearCharacterGalois.closure beta ⟨(z : A), hCM z.property⟩) hs
  exact (LinearMap.congr_fun hr v).trans (by simp)

variable [Finite K]

/-- The same original faithful B3 construction. The retained upper bounds
are the proposition's hypotheses. The original factor map and its Lang torus
are connected by literal equalities, and all matching candidates are derived. -/
theorem exists_original_faithful_pair
    (p : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
    (hK : Nat.card K = p ^ 2)
    (hN : ∀ x, j x ∈ N)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) F) = -1)
    (hnoncomm : ¬ IsMulCommutative N)
    (hC : Subgroup.centralizer (N : Set A) =
      Subgroup.zpowers (j (diagonalHom (-1), 1)))
    (phi : A) (a m : ℕ)
    (hcomp : N.IsComplement' (Subgroup.zpowers phi))
    (horder : orderOf phi = 2 ^ a * m)
    {T : Type*} [CommGroup T] (psi : MulAut T)
    (hLang : ∀ t : T, ∃ b : T, b⁻¹ * (psi ^ (2 ^ a * m)) b = t)
    (iota : fixedTorus psi (2 ^ a * m) →* A)
    (td : Kˣ → fixedTorus psi (2 ^ a * m))
    (hTd : ∀ t, iota (td t) = j (diagonalHom t, 1))
    (hTdFixed : ∀ t, torusAutomorphism psi (2 ^ a * m) (td t) = td t)
    (hF : ∀ t, phi * iota t = iota (torusAutomorphism psi (2 ^ a * m) t) * phi)
    (hTN : ∀ t, iota t ∈ N)
    (hTU : ∀ t (u : Multiplicative F),
      Commute (iota t) (j (1, SL2BruhatCoordinatesR19.upperHom u)))
    (hphiU : ∀ u : Multiplicative F,
      Commute phi (j (1, SL2BruhatCoordinatesR19.upperHom u)))
    (rho : OrdinaryIrreducibleCharacter N)
    (X : CharacterExtensions N (Irr.ofOrdinary rho))
    (hBrauer : BrauerRealisationInput A)
    (hfaithful : X (j (diagonalHom (-1), 1)) = -X 1)
    (hX : X.val.field ≤ cyclotomicField (8 * 2 ^ a * p))
    (hvalues : ∀ b : (N ⊔ Subgroup.zpowers (phi ^ (2 ^ a)) : Subgroup A),
      X (b : A) ∈ cyclotomicField (8 * p)) :
    ∃ d : Kˣ, orderOf d = 8 ∧
      ∃ h : A, QuotientGroup.mk' N h = QuotientGroup.mk' N phi ∧
      ∃ P : CyclotomicMatchedPairData N
        (CyclicNormCarrier.carrier (productMap j d).range h) rho (conjugationImage N),
        P.alpha.field = cyclotomicField (8 * p) ∧
        P.upperDimension = X.val.realization.degree ∧
        HEq P.upper (hBrauer.realise X.val.realization).representation ∧
        P.lowerDimension = 1 ∧
        N ⊓ CyclicNormCarrier.carrier (productMap j d).range h = (productMap j d).range := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hA : ¬ IsMulCommutative A := by
    intro hc
    letI := hc
    apply hnoncomm
    exact inferInstance
  obtain ⟨d, hd, e, he, _, hc, beta, hbetaD, _, hfield, hbetaZ⟩ :=
    exists_original_product_line j p hp hodd hK hker hA
  let M := (productMap j d).range
  let D : M := e (torusGenerator d, 1)
  have hD : (D : A) = iota (td d) := by
    rw [hTd, he]
    change j (diagonalHom d, SL2BruhatCoordinatesR19.upperHom 1) = _
    rw [map_one]
  have hC' : Subgroup.centralizer (N : Set A) = Subgroup.zpowers ((D : A) ^ 4) := by
    rw [hc]
    exact hC
  obtain ⟨hCM, hscalar⟩ := scalar_from_faithful_sign N rho X hBrauer M D beta hC'
    hbetaZ (by rw [hc]; exact hfaithful)
  have hTM (t : fixedTorus psi (2 ^ a * m)) :
      iota t ∈ Subgroup.centralizer (M : Set A) := by
    apply centralizes_product j (iota t) _ (hTU t) d
    intro c
    rw [← hTd]
    exact (Commute.all t (td c)).map iota
  have hphiM : phi ∈ Subgroup.centralizer (M : Set A) := by
    apply centralizes_product j phi _ hphiU d
    intro c
    rw [← hTd]
    exact (hF (td c)).trans (by rw [hTdFixed])
  have hphi : phi ^ (2 ^ a * m) = 1 := by rw [← horder]; exact pow_orderOf_eq_one phi
  have hlifts (k : Fin (2 ^ a)) : ∃ g : fixedTorus psi (2 ^ a * m),
      QuotientGroup.mk' N (iota g * phi) = QuotientGroup.mk' N phi ∧
      iota g * phi ∈ Subgroup.centralizer (M : Set A) ∧
      (iota g * phi) ^ (2 ^ a * m) = (D : A) ^ (m * (k : ℕ)) := by
    rw [hD]
    exact B3FixedTorusLangLiftsR43.exists_original_lift psi (2 ^ a * m) hLang
      iota phi hF N M hTN hTM hphiM m hphi (td d) (hTdFixed d) k
  choose lift hquot hcentral hpower using hlifts
  let family : ∀ k : Fin (2 ^ a), CyclicNormMatching.Candidate N phi a 8 m p k := fun k =>
    { subgroup := M
      proper := product_proper N j hN hnoncomm d
      beta := beta
      field := hfield
      central := D
      lift := iota (lift k) * phi
      lift_quotient := hquot k
      lift_centralizes := hcentral k
      power := hpower k
      beta_central := congrArg (fun z : ℂˣ => (z : ℂ)) hbetaD
      centralizer_le := hCM }
  have hcop : Nat.Coprime 8 p := by
    simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using hodd.coprime_two_left.pow_left 3
  obtain ⟨k, P, hf, hr, hR, hl, _, hi⟩ :=
    CyclicNormMatching.exists_matched_pair N rho X hBrauer
      (hBrauer.realise X.val.realization).representation
      (fun g => ((hBrauer.realise X.val.realization).affords g).trans
        (congrFun X.val.realization_character g))
      phi a 8 m p hcomp horder (by decide) hodd hcop hX hvalues family
      (fun _ => hscalar)
  exact ⟨d, hd, iota (lift k) * phi, hquot k, P, hf, hr, hR, hl, hi⟩

end Feit.B3FaithfulOriginalMatchingR43
