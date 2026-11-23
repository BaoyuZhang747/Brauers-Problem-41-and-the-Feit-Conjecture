import Feit.HigherBPairedPrimeProductLineR54
import Feit.HigherBPairedSwappedNormLiftR54
import Feit.CyclicNormMatchingTheorem
import Feit.CentralizerScalar
import Feit.OrdinaryFixedRealizationR2

/-! Original higher-B paired branch, even field degree. The actual prime-field
SL3 x SL2 product line and proved swapped finite-field norm are joined inside
the SAME N and ambient A. The central scalar is derived from X|N=rho and the
actual central character, without a faithful-sign restriction. No Candidate,
norm-lift, matched-pair or family conclusion is supplied as an input.
Root/torus embeddings, full-centralizer identification, field covariance,
the selected order-eight unit and upper extension bounds remain explicit
original geometric/representation interpretation data. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBPairedOriginalMatchingR54
open HigherBPairedPrimeProductLineR54 CyclicComplexPairingR3
open scoped MatrixGroups

variable {A : Type} [Group A] [Finite A] (N : Subgroup A) [N.Normal]

/-- Exact central-character agreement for the prescribed extension; no
faithfulness or chosen sign is required. -/
theorem scalar_from_original_center
    (rho : OrdinaryIrreducibleCharacter N)
    (X : CharacterExtensions N (Irr.ofOrdinary rho))
    (hBrauer : BrauerRealisationInput A) (M : Subgroup A) (beta : M →* ℂˣ)
    (hC : Subgroup.centralizer (N : Set A) = (Subgroup.center N).map N.subtype)
    (hZM : ∀ z : Subgroup.center N, ((z : N) : A) ∈ M)
    (hbeta : ∀ z : Subgroup.center N,
      beta ⟨((z : N) : A), hZM z⟩ = rho.centralCharacter z) :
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
  have hCM : Subgroup.centralizer (N : Set A) ≤ M := by
    intro z hz
    rw [hC] at hz
    obtain ⟨w, hw, he⟩ := hz
    exact he ▸ hZM ⟨w, hw⟩
  have hdim : (X.val.realization.degree : ℂ) = (rho.degree : ℂ) := by
    calc
      _ = X 1 := X.val.realization.character_one.symm.trans
        (congrFun X.val.realization_character 1)
      _ = rho.character 1 := X.property 1
      _ = _ := rho.character_one
  refine ⟨hCM, ?_⟩
  intro z v
  obtain ⟨w, hw, he⟩ := (show (z : A) ∈ (Subgroup.center N).map N.subtype by
    rw [← hC]; exact z.property)
  let zN : Subgroup.center N := ⟨w, hw⟩
  have heA : ((zN : N) : A) = (z : A) := he
  have htrace : S.character (z : A) = rho.character (zN : N) := by
    change X.val.realization.character (z : A) = _
    rw [congrFun X.val.realization_character (z : A), ← heA]
    exact X.property (zN : N)
  have hzScalar : (CentralizerScalar.character N S z : ℂ) =
      (rho.centralCharacter zN : ℂ) := by
    rw [← CentralizerScalar.normalized_trace,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, htrace, hdim]
    exact (rho.centralCharacter_coe_eq_character_div_degree zN).symm
  have hb : beta ⟨(z : A), hCM z.property⟩ = CentralizerScalar.character N S z := by
    apply Units.ext
    have hm : (⟨(z : A), hCM z.property⟩ : M) =
        ⟨((zN : N) : A), hZM zN⟩ := Subtype.ext heA.symm
    rw [hm, hbeta, hzScalar]
  have hs : S (z : A) =
      ((LinearCharacterGalois.closure beta ⟨(z : A), hCM z.property⟩ :
        cyclotomicClosure) : ℂ) •
          (1 : Module.End ℂ (Fin X.val.realization.degree → ℂ)) := by
    rw [LinearCharacterGalois.closure_coe, hb]
    exact CentralizerScalar.representation_eq_scalar N S z
  have hr := OrdinaryFixedRealizationR2.scalar X.val.realization hBrauer
    (z : A) (LinearCharacterGalois.closure beta ⟨(z : A), hCM z.property⟩) hs
  exact (LinearMap.congr_fun hr v).trans (by simp)

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  (iota : SL(3, F) × SL(2, F) →* N) (basis : Module.Basis (Fin 2) F K)

def ambientProduct (d : Kˣ) : Subgroup.center N × Factors (F := F) d →* A :=
  N.subtype.comp (centralProduct iota basis d)

theorem ambientProduct_proper (d : Kˣ) (hnoncomm : ¬ IsMulCommutative N) :
    (ambientProduct N iota basis d).range < N := by
  have hle : (ambientProduct N iota basis d).range ≤ N := by
    rintro _ ⟨x, rfl⟩
    exact (centralProduct iota basis d x).property
  apply lt_of_le_of_ne hle
  intro he
  apply hnoncomm
  refine ⟨⟨fun x y => ?_⟩⟩
  have hx : (x : A) ∈ (ambientProduct N iota basis d).range := by
    rw [he]; exact x.property
  have hy : (y : A) ∈ (ambientProduct N iota basis d).range := by
    rw [he]; exact y.property
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  apply Subtype.ext
  change (x : A) * y = (y : A) * x
  rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm' a b]

theorem centralizes_ambientProduct (g : A)
    (hZ : ∀ z : Subgroup.center N, Commute g ((z : N) : A))
    (hT : ∀ t : Kˣ, Commute g ((iota (E7DiagonalPrimeLeviR44.normCorrected basis t, 1) : N) : A))
    (hU : ∀ u : Multiplicative F, Commute g
      ((iota (1, SL2BruhatCoordinatesR19.upperHom u) : N) : A)) (d : Kˣ) :
    g ∈ Subgroup.centralizer ((ambientProduct N iota basis d).range : Set A) := by
  apply Subgroup.mem_centralizer_iff.mpr
  rintro x ⟨y, rfl⟩
  have hs : ambientProduct N iota basis d y = ((y.1 : N) : A) *
      (((iota (E7DiagonalPrimeLeviR44.normCorrected basis y.2.1.val, 1) : N) : A) *
        ((iota (1, SL2BruhatCoordinatesR19.upperHom y.2.2.val) : N) : A)) := by
    change ((y.1 : N) : A) *
      ((iota (E7DiagonalPrimeLeviR44.normCorrected basis y.2.1.val,
        SL2BruhatCoordinatesR19.upperHom y.2.2.val) : N) : A) = _
    congr 1
    change (N.subtype.comp iota)
      (E7DiagonalPrimeLeviR44.normCorrected basis y.2.1.val,
        SL2BruhatCoordinatesR19.upperHom y.2.2.val) =
      (N.subtype.comp iota) (E7DiagonalPrimeLeviR44.normCorrected basis y.2.1.val, 1) *
        (N.subtype.comp iota) (1, SL2BruhatCoordinatesR19.upperHom y.2.2.val)
    rw [← map_mul]
    simp only [Prod.mk_mul_mk, mul_one, one_mul]
  rw [hs]
  exact ((hZ y.1).mul_right ((hT y.2.1.val).mul_right (hU y.2.2.val))).eq.symm

variable {E : Type} [Field E] [Algebra K E] [Finite E]

/-- Original B14--15 even-field join. Its candidates, full-centralizer
scalar agreement and same-X matched pair are constructed, not assumed. -/
theorem exists_original_even_pair
    (hiota : Function.Injective iota) (hneg : (-1 : F) ≠ 1)
    (hcenter : ∀ z : Subgroup.center N,
      (z : N) = 1 ∨ (z : N) = iota (1, E6CyclicSubgroupR38.diagonalHom (-1)))
    (hZ : Nat.card (Subgroup.center N) = 2) (hnoncomm : ¬ IsMulCommutative N)
    (rho : OrdinaryIrreducibleCharacter N)
    (X : CharacterExtensions N (Irr.ofOrdinary rho))
    (hBrauer : BrauerRealisationInput A)
    (hC : Subgroup.centralizer (N : Set A) = (Subgroup.center N).map N.subtype)
    (d : Kˣ) (hd : orderOf d = 8) (p : ℕ) [CharP F p]
    (hp : p.Prime) (hodd : Odd p) (hcard : Nat.card K = p ^ 2)
    (phi : A) (a m : ℕ)
    (hcomp : N.IsComplement' (Subgroup.zpowers phi))
    (horder : orderOf phi = 2 ^ a * m)
    (hperiod : SwappedFiniteFieldCarrier.period K E = 2 ^ a * m)
    (tau : Eˣ × Eˣ →* A)
    (hTd : ∀ t : Kˣ, tau (SwappedFiniteFieldCarrier.basePair K E p t) =
      ((iota (E7DiagonalPrimeLeviR44.normCorrected basis t, 1) : N) : A))
    (hF : ∀ t, phi * tau t = tau (SwappedFiniteFieldNorm.action p t) * phi)
    (hTN : ∀ t, tau t ∈ N)
    (hTU : ∀ t (u : Multiplicative F), Commute (tau t)
      ((iota (1, SL2BruhatCoordinatesR19.upperHom u) : N) : A))
    (hphiU : ∀ u : Multiplicative F, Commute phi
      ((iota (1, SL2BruhatCoordinatesR19.upperHom u) : N) : A))
    (hphiZ : ∀ z : Subgroup.center N, Commute phi ((z : N) : A))
    (hX : X.val.field ≤ cyclotomicField (8 * 2 ^ a * p))
    (hvalues : ∀ b : (N ⊔ Subgroup.zpowers (phi ^ (2 ^ a)) : Subgroup A),
      X (b : A) ∈ cyclotomicField (8 * p)) :
    ∃ h : A, QuotientGroup.mk' N h = QuotientGroup.mk' N phi ∧
      ∃ P : CyclotomicMatchedPairData N
        (CyclicNormCarrier.carrier (ambientProduct N iota basis d).range h)
        rho (conjugationImage N),
        P.alpha.field = cyclotomicField (8 * p) ∧
        P.upperDimension = X.val.realization.degree ∧
        HEq P.upper (hBrauer.realise X.val.realization).representation ∧
        P.lowerDimension = 1 ∧
        N ⊓ CyclicNormCarrier.carrier (ambientProduct N iota basis d).range h =
          (ambientProduct N iota basis d).range := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨e0, he0, _, beta0, hz0, hd0, _, hf0⟩ :=
    original_product_line iota basis hiota hneg hcenter hZ hnoncomm rho d p hp hodd hd
  have hinj : Function.Injective (ambientProduct N iota basis d) :=
    Subtype.val_injective.comp (centralProduct_injective iota basis hiota hneg hcenter d)
  let e := MonoidHom.ofInjective hinj
  let M := (ambientProduct N iota basis d).range
  let beta : M →* ℂˣ := beta0.comp (e.symm.trans e0).toMonoidHom
  have hbe (x : Subgroup.center N × Factors (F := F) d) : beta (e x) = beta0 (e0 x) := by
    simp [beta]
  have hf : characterField (fun x => (beta x : ℂ)) = cyclotomicField (8 * p) :=
    (characterField_comp_eq_of_surjective (fun x => (beta0 x : ℂ))
      (e.symm.trans e0) (e.symm.trans e0).surjective).trans hf0
  have he (x : Subgroup.center N × Factors (F := F) d) :
      (e x : A) = ambientProduct N iota basis d x := rfl
  have hzA (z : Subgroup.center N) : (e (z, 1) : A) = ((z : N) : A) := by
    rw [he]
    change N.subtype ((z : N) * factorsMap iota basis d 1) = _
    rw [map_one, mul_one]
    rfl
  have hZM (z : Subgroup.center N) : ((z : N) : A) ∈ M := hzA z ▸ (e (z, 1)).property
  have hbZ (z : Subgroup.center N) : beta ⟨((z : N) : A), hZM z⟩ = rho.centralCharacter z := by
    have hez : (⟨((z : N) : A), hZM z⟩ : M) = e (z, 1) := Subtype.ext (hzA z).symm
    rw [hez, hbe, hz0]
  obtain ⟨hCM, hscalar⟩ := scalar_from_original_center N rho X hBrauer M beta hC hZM hbZ
  let D : M := e (1, torusGenerator d, 1)
  have hD : (D : A) = tau (SwappedFiniteFieldCarrier.basePair K E p d) := by
    rw [hTd]
    change N.subtype (1 * iota (E7DiagonalPrimeLeviR44.normCorrected basis d,
      SL2BruhatCoordinatesR19.upperHom 1)) = _
    rw [map_one, one_mul]
    rfl
  have hTM (t : Eˣ × Eˣ) : tau t ∈ Subgroup.centralizer (M : Set A) := by
    apply centralizes_ambientProduct N iota basis (tau t) _ _ (hTU t) d
    · intro z
      have hc : Commute (⟨tau t, hTN t⟩ : N) (z : N) :=
        Subgroup.mem_center_iff.mp z.property _
      exact hc.map N.subtype
    · intro c
      rw [← hTd]
      exact (Commute.all t (SwappedFiniteFieldCarrier.basePair K E p c)).map tau
  have hphiM : phi ∈ Subgroup.centralizer (M : Set A) := by
    apply centralizes_ambientProduct N iota basis phi hphiZ _ hphiU d
    intro c
    rw [← hTd]
    exact (hF _).trans (by rw [SwappedFiniteFieldCarrier.basePair_fixed K E p hcard])
  have hphi : phi ^ SwappedFiniteFieldCarrier.period K E = 1 := by
    rw [hperiod, ← horder]; exact pow_orderOf_eq_one phi
  have hlifts (k : Fin (2 ^ a)) : ∃ x : Eˣ,
      QuotientGroup.mk' N (tau (x, 1) * phi) = QuotientGroup.mk' N phi ∧
      tau (x, 1) * phi ∈ Subgroup.centralizer (M : Set A) ∧
      (tau (x, 1) * phi) ^ (2 ^ a * m) = (D : A) ^ (m * (k : ℕ)) := by
    rw [← hperiod]
    exact HigherBPairedSwappedNormLiftR54.exists_original_lift K E p hcard
      N M tau phi hF hTN hTM hphiM hphi d (D : A) hD.symm m k
  choose lift hquot hcentral hpower using hlifts
  let family : ∀ k : Fin (2 ^ a), CyclicNormMatching.Candidate N phi a 8 m p k := fun k =>
    { subgroup := M
      proper := ambientProduct_proper N iota basis d hnoncomm
      beta := beta
      field := hf
      central := D
      lift := tau (lift k, 1) * phi
      lift_quotient := hquot k
      lift_centralizes := hcentral k
      power := hpower k
      beta_central := congrArg (fun z : ℂˣ => (z : ℂ)) ((hbe _).trans hd0)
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
  exact ⟨tau (lift k, 1) * phi, hquot k, P, hf, hr, hR, hl, hi⟩

end Feit.HigherBPairedOriginalMatchingR54
