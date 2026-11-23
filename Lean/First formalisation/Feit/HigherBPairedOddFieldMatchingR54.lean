import Feit.HigherBPairedOriginalMatchingR54

/-! The original higher-B paired f_2=1 edge. The only candidate is the
positive field operator itself: no torus norm or selected lift is assumed.
The original same subgroup, beta, X and central scalar construction are reused.
Actual root/centre/full-actor interpretation and X's field bound stay explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBPairedOddFieldMatchingR54
open HigherBPairedPrimeProductLineR54 HigherBPairedOriginalMatchingR54
open CyclicComplexPairingR3
open scoped MatrixGroups
variable {A F K : Type} [Group A] [Finite A] [Field F] [Field K] [Algebra F K]
  (N : Subgroup A) [N.Normal]
  (iota : SL(3, F) × SL(2, F) →* N) (basis : Module.Basis (Fin 2) F K)

theorem exists_original_odd_field_pair
    (hiota : Function.Injective iota) (hneg : (-1 : F) ≠ 1)
    (hcenter : ∀ z : Subgroup.center N,
      (z : N) = 1 ∨ (z : N) = iota (1, E6CyclicSubgroupR38.diagonalHom (-1)))
    (hZ : Nat.card (Subgroup.center N) = 2) (hnoncomm : ¬ IsMulCommutative N)
    (rho : OrdinaryIrreducibleCharacter N)
    (X : CharacterExtensions N (Irr.ofOrdinary rho))
    (hBrauer : BrauerRealisationInput A)
    (hC : Subgroup.centralizer (N : Set A) = (Subgroup.center N).map N.subtype)
    (d : Kˣ) (hd : orderOf d = 8) (p : ℕ) [CharP F p]
    (hp : p.Prime) (hodd : Odd p)
    (phi : A) (m : ℕ)
    (hcomp : N.IsComplement' (Subgroup.zpowers phi))
    (horder : orderOf phi = m)
    (hphiT : ∀ t : Kˣ, Commute phi
      ((iota (E7DiagonalPrimeLeviR44.normCorrected basis t, 1) : N) : A))
    (hphiU : ∀ u : Multiplicative F, Commute phi
      ((iota (1, SL2BruhatCoordinatesR19.upperHom u) : N) : A))
    (hphiZ : ∀ z : Subgroup.center N, Commute phi ((z : N) : A))
    (hX : X.val.field ≤ cyclotomicField (8 * p)) :
    ∃ P : CyclotomicMatchedPairData N
        (CyclicNormCarrier.carrier (ambientProduct N iota basis d).range phi)
        rho (conjugationImage N),
        P.alpha.field = cyclotomicField (8 * p) ∧
        P.upperDimension = X.val.realization.degree ∧
        HEq P.upper (hBrauer.realise X.val.realization).representation ∧
        P.lowerDimension = 1 ∧
        N ⊓ CyclicNormCarrier.carrier (ambientProduct N iota basis d).range phi =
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
  have hphiM : phi ∈ Subgroup.centralizer (M : Set A) :=
    centralizes_ambientProduct N iota basis phi hphiZ hphiT hphiU d
  have hphi : phi ^ m = 1 := by rw [← horder]; exact pow_orderOf_eq_one phi
  let family : ∀ k : Fin (2 ^ 0), CyclicNormMatching.Candidate N phi 0 8 m p k := fun k =>
    { subgroup := M
      proper := ambientProduct_proper N iota basis d hnoncomm
      beta := beta
      field := hf
      central := D
      lift := phi
      lift_quotient := rfl
      lift_centralizes := hphiM
      power := by
        have hk : (k : ℕ) = 0 := by have h := k.isLt; norm_num at h; omega
        simpa only [pow_zero, one_mul, hk, Nat.mul_zero] using hphi
      beta_central := congrArg (fun z : ℂˣ => (z : ℂ)) ((hbe _).trans hd0)
      centralizer_le := hCM }
  have hcop : Nat.Coprime 8 p := by
    simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using hodd.coprime_two_left.pow_left 3
  have hvalues : ∀ b : (N ⊔ Subgroup.zpowers (phi ^ (2 ^ 0)) : Subgroup A),
      X (b : A) ∈ cyclotomicField (8 * p) := by
    intro b
    exact hX (mem_characterField (X.val : A → ℂ) (b : A))
  obtain ⟨k, P, hf, hr, hR, hl, _, hi⟩ :=
    CyclicNormMatching.exists_matched_pair N rho X hBrauer
      (hBrauer.realise X.val.realization).representation
      (fun g => ((hBrauer.realise X.val.realization).affords g).trans
        (congrFun X.val.realization_character g))
      phi 0 8 m p hcomp (by simpa only [pow_zero, one_mul] using horder)
      (by decide) hodd hcop (by simpa only [pow_zero, mul_one] using hX)
      hvalues family (fun _ => hscalar)
  exact ⟨P, hf, hr, hR, hl, hi⟩

end Feit.HigherBPairedOddFieldMatchingR54
