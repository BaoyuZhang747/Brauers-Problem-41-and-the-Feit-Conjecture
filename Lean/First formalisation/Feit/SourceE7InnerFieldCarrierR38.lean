import Feit.E7OriginalTorusLiftR38
import Feit.CyclicNormMatchingTheorem
import Feit.CentralizerScalar
import Feit.OrdinaryFixedRealizationR2
import Feit.PrimeFieldMatrixCarrier
import Feit.OuterSemidirectCentralizerR38

/-! Same-original odd-E7 caller. The product and torus-Lang bridges are
separate native modules; this joins them to the same X/R and lower line. -/

noncomputable section
namespace Feit.SourceE7InnerFieldCarrierR38
open Matrix CyclicAutomorphismAmbient E7OriginalProductLineR38 E7OriginalTorusLiftR38

variable {F L N : Type*} [Field F] [Field L] [Algebra F L] [Group N]
  (iota : SpecialLinearGroup MatrixSignQuotient.I F →* N)
  (basis : Module.Basis (Fin 2) F L)

private theorem automorphism_fixes_center (phi : MulAut N)
    (hZ : Nat.card (Subgroup.center N) = 2) (x : Subgroup.center N) : phi x = x := by
  obtain ⟨z, hz, huniq⟩ := (Nat.card_eq_two_iff' (1 : Subgroup.center N)).mp hZ
  by_cases hx : x = 1
  · subst x
    exact map_one phi
  · have hphi : Subgroup.centerCongr phi x ≠ 1 := by
      intro he
      apply hx
      exact (Subgroup.centerCongr phi).injective (he.trans (map_one _).symm)
    exact congrArg Subtype.val ((huniq _ hphi).trans (huniq x hx).symm)

private def centralInl (phi : MulAut N) : Subgroup.center N →*
    Subgroup.centralizer ((normal phi : Subgroup (Ambient phi)) : Set (Ambient phi)) where
  toFun z := ⟨SemidirectProduct.inl z, by
    apply Subgroup.mem_centralizer_iff.mpr
    intro n hn
    have he : n = SemidirectProduct.inl n.left := by
      apply SemidirectProduct.ext
      · rfl
      · exact hn
    rw [he, ← map_mul, ← map_mul]
    exact congrArg (SemidirectProduct.inl : N →* Ambient phi)
      (Subgroup.mem_center_iff.mp z.property n.left)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' z w := Subtype.ext (map_mul _ _ _)

private def ambientProduct (phi : MulAut N) (c : Lˣ) :
    Subgroup.center N × Factors (F := F) c →* Ambient phi :=
  (SemidirectProduct.inl : N →* Ambient phi).comp (centralProduct iota basis c)

private def productTorus (phi : MulAut N) (c : Lˣ) : (ambientProduct iota basis phi c).range :=
  ⟨ambientProduct iota basis phi c (1, torusGenerator c, 1),
    ⟨(1, torusGenerator c, 1), rfl⟩⟩

private def productUnipotent (phi : MulAut N) (c : Lˣ) : (ambientProduct iota basis phi c).range :=
  ⟨ambientProduct iota basis phi c (1, 1, unipotentGenerator (F := F)),
    ⟨(1, 1, unipotentGenerator (F := F)), rfl⟩⟩

private theorem ambientProduct_injective (phi : MulAut N)
    (hker : iota.ker = MatrixSignQuotient.signs F) (h2 : (2 : F) ≠ 0) (c : Lˣ) :
    Function.Injective (ambientProduct iota basis phi c) :=
  SemidirectProduct.inl_injective.comp (centralProduct_injective iota basis hker h2 c)

private theorem ambientProduct_proper (phi : MulAut N) (c : Lˣ)
    (hnoncomm : ¬ IsMulCommutative N) :
    (ambientProduct iota basis phi c).range < normal phi := by
  have h := (Subgroup.map_lt_map_iff_of_injective
    (f := (SemidirectProduct.inl : N →* Ambient phi))
    SemidirectProduct.inl_injective).mpr (centralProduct_proper iota basis c hnoncomm)
  simpa only [ambientProduct, MonoidHom.range_comp, ← MonoidHom.range_eq_map,
    SemidirectProduct.range_inl_eq_ker_rightHom, normal] using h

private def fieldGenerator (phi : MulAut N) : Ambient phi :=
  SemidirectProduct.inr (generatorAut phi)

private theorem complement (phi : MulAut N) :
    (normal phi).IsComplement' (Subgroup.zpowers (fieldGenerator phi)) := by
  classical
  have hrange : (SemidirectProduct.inr : Subgroup.zpowers phi →* Ambient phi).range =
      Subgroup.zpowers (fieldGenerator phi) := by
    have htop : Subgroup.zpowers (generatorAut phi) = ⊤ := by
      apply top_unique
      intro x _
      exact subgroup_generator phi x
    rw [fieldGenerator, ← MonoidHom.map_zpowers, htop, ← MonoidHom.range_eq_map]
  rw [← hrange]
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · apply disjoint_iff_inf_le.mpr
    rintro x ⟨hx, q, rfl⟩
    have hq : q = 1 := hx
    simpa only [hq, map_one] using (Subgroup.one_mem (⊥ : Subgroup (Ambient phi)))
  · apply Set.eq_univ_iff_forall.mpr
    intro x
    exact ⟨SemidirectProduct.inl x.left, (by simp [normal]),
      SemidirectProduct.inr x.right, ⟨x.right, rfl⟩,
      (SemidirectProduct.mk_eq_inl_mul_inr x.right x.left).symm⟩

private theorem fieldGenerator_order (phi : MulAut N) :
    orderOf (fieldGenerator phi) = orderOf phi := by
  exact (orderOf_injective
    (SemidirectProduct.inr : Subgroup.zpowers phi →* Ambient phi)
    SemidirectProduct.inr_injective (generatorAut phi)).trans
      (orderOf_injective (Subgroup.zpowers phi).subtype Subtype.val_injective
        (generatorAut phi)).symm

private def standardUnit (n : ℕ) [NeZero n] : ℂˣ :=
  Units.map cyclotomicClosure.subtype.toMonoidHom
    (Units.mk0 (CanonicalCyclicExtension.primitiveRoot n)
      ((CanonicalCyclicExtension.primitiveRoot_isPrimitive n).ne_zero (NeZero.ne n)))

private theorem standardUnit_primitive (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (standardUnit n : ℂ) n :=
  (CanonicalCyclicExtension.primitiveRoot_isPrimitive n).map_of_injective
    (f := cyclotomicClosure.subtype) Subtype.val_injective

/- ROOT authored the following quotient transport. It is reviewed with this
complete caller, rather than promoted to a separate compiled dependency. -/
private theorem outer_action_of_surjective_quotient
    {N K Q : Type*} [Group N] [Group K] [Group Q]
    (p : N →* K) (hp : Function.Surjective p)
    (phi : Q →* MulAut N) (psi : Q →* MulAut K)
    (hcov : ∀ q x, p (phi q x) = psi q (p x))
    (houter : ∀ q, psi q ∈ (MulAut.conj : K →* MulAut K).range → q = 1) :
    ∀ q, phi q ∈ (MulAut.conj : N →* MulAut N).range → q = 1 := by
  intro q hq
  obtain ⟨n, hn⟩ := hq
  apply houter q
  refine ⟨p n, ?_⟩
  apply MulEquiv.ext
  intro k
  obtain ⟨x, rfl⟩ := hp k
  rw [← hcov q x, ← hn]
  simp only [MulAut.conj_apply, map_mul, map_inv]

private theorem torusOrder_coprime (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (PrimeFieldMatrixCarrier.torusOrder p).Coprime p := by
  have h8 : Nat.Coprime 8 p := by
    simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using hodd.coprime_two_left.pow_left 3
  unfold PrimeFieldMatrixCarrier.torusOrder
  split_ifs with hp3
  · exact h8
  · have h3 : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr (by
      intro h
      rcases (Nat.dvd_prime hp).mp h with h | h
      · norm_num at h
      · exact hp3 h.symm)
    simpa only [show (8 : ℕ) * 3 = 24 by decide] using h8.mul_left h3

section Matching

variable [Finite N] {G : Type*} [Group G]
  (phi : MulAut N) (inc : N →* G) (hinc : Function.Injective inc)
  (Frob : G →* G) (a B m p : ℕ) [NeZero B] [NeZero p] [CharP F p]
  (hphi : ∀ n : N, inc (phi n) = Frob (inc n))
  (hfixed : ∀ x : G, Frob^[2 ^ a * m] x = x → ∃ n : N, inc n = x)
  (T : Subgroup G) [IsMulCommutative T]
  (hstable : ∀ x ∈ T, Frob x ∈ T)
  (hLang : ∀ t : T, ∃ b : T, (b : G)⁻¹ * Frob^[2 ^ a * m] b = t)
  (hker : iota.ker = MatrixSignQuotient.signs F) (h2 : (2 : F) ≠ 0)
  (hnoncomm : ¬ IsMulCommutative N) (hZ : Nat.card (Subgroup.center N) = 2)
  (horder : orderOf phi = 2 ^ a * m) (hfour : 4 ∣ B) (hp : Odd p)
  (hcoprime : B.Coprime p)

include hinc hphi hfixed hstable hLang hker h2 hnoncomm hZ horder hfour hp hcoprime in
/- The full-centralizer equality here is an internal join from the separate
native outer-action lemma. It is not part of the published structural input.
The public original wrapper will discharge it for the actual field action. -/
private theorem matching_from_same_torus
    (hcentralizer : Subgroup.centralizer ((normal phi : Subgroup (Ambient phi)) :
        Set (Ambient phi)) = (Subgroup.center N).map
          (SemidirectProduct.inl : N →* Ambient phi))
    (c : Lˣ) (hc : orderOf c = B)
    (hcT : inc (iota (FiniteFieldMatrixCarrier.torus basis c)) ∈ T)
    (hTu : ∀ t ∈ T, Commute t (inc (iota (FiniteFieldMatrixCarrier.unipotent basis))))
    (hC : phi (iota (FiniteFieldMatrixCarrier.torus basis c)) =
      iota (FiniteFieldMatrixCarrier.torus basis c))
    (hU : phi (iota (FiniteFieldMatrixCarrier.unipotent basis)) =
      iota (FiniteFieldMatrixCarrier.unipotent basis))
    (rho : OrdinaryIrreducibleCharacter (normal phi))
    (X : CharacterExtensions (normal phi) (Irr.ofOrdinary rho))
    (hBrauer : BrauerRealisationInput (Ambient phi))
    (hX : X.val.field ≤ cyclotomicField (B * 2 ^ a * p))
    (hvalues : ∀ b : (normal phi ⊔ Subgroup.zpowers (fieldGenerator phi ^ (2 ^ a)) :
        Subgroup (Ambient phi)), X (b : Ambient phi) ∈ cyclotomicField (B * p)) :
    let M := (ambientProduct iota basis phi c).range
    let R := (hBrauer.realise X.val.realization).representation
    M < normal phi ∧
    ∃ beta : M →* ℂˣ,
      characterField (fun x => (beta x : ℂ)) = cyclotomicField (B * p) ∧
      (beta (productTorus iota basis phi c) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I / B) ∧
      (beta (productUnipotent iota basis phi c) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I / p) ∧
      (∀ z : Subgroup.center N, ∀ hz : SemidirectProduct.inl (z : N) ∈ M,
        (beta ⟨SemidirectProduct.inl (z : N), hz⟩ : ℂ) =
          X (SemidirectProduct.inl (z : N)) / X 1) ∧
      ∃ j : Fin (2 ^ a), ∃ h : Ambient phi,
        h.right = generatorAut phi ∧
        h ^ (2 ^ a * m) = SemidirectProduct.inl
          (iota (FiniteFieldMatrixCarrier.torus basis c) ^ (m * (j : ℕ))) ∧
        ∃ Y : CyclicNormCarrier.carrier M h →* ℂˣ,
          (∀ x : M, Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier M h) x) = beta x) ∧
          Y (CyclicNormCarrier.generator M h) = standardUnit (B * 2 ^ a) ^ (j : ℕ) ∧
        ∃ P : CyclotomicMatchedPairData (normal phi) (CyclicNormCarrier.carrier M h)
            rho (conjugationImage (normal phi)),
          P.alpha.field = cyclotomicField (B * p) ∧
          P.upperDimension = X.val.realization.degree ∧ HEq P.upper R ∧
          P.lowerDimension = 1 ∧
          HEq P.lower (CyclotomicLinearCharacter.representation Y) ∧
          normal phi ⊓ CyclicNormCarrier.carrier M h = M := by
  classical
  letI := CharacterExtensions.realization_restriction_irreducible
    (normal phi) (Irr.ofOrdinary rho) X
  let S := X.val.realization.representation
  let epsilon := (CentralizerScalar.character (normal phi) S).comp (centralInl phi)
  have hepsilon (z : Subgroup.center N) : (epsilon z : ℂ) = 1 ∨ (epsilon z : ℂ) = -1 := by
    apply CyclicCarrierValueField.sign_of_exponent_two epsilon
    intro w
    simpa only [hZ] using (pow_card_eq_one' (x := w))
  obtain ⟨e0, he0, hproper0, beta0, hz0, hd0, hu0, hfield0⟩ :=
    original_product_line iota basis hker h2 hnoncomm epsilon hepsilon c B p hc
      (NeZero.pos B) (NeZero.pos p) hcoprime (standardUnit B) (standardUnit p)
      (standardUnit_primitive B) (standardUnit_primitive p)
  let M := (ambientProduct iota basis phi c).range
  let e := MonoidHom.ofInjective (ambientProduct_injective iota basis phi hker h2 c)
  let betaBase := beta0.comp e0.toMonoidHom
  let beta : M →* ℂˣ := CyclicCarrierValueField.transport e betaBase
  have hbeta (x : Subgroup.center N × Factors (F := F) c) : beta (e x) = betaBase x :=
    CyclicCarrierValueField.transport_apply e betaBase x
  have hfield : characterField (fun x => (beta x : ℂ)) = cyclotomicField (B * p) := by
    rw [CyclicCarrierValueField.transport_field]
    exact (characterField_comp_eq_of_surjective (fun x => (beta0 x : ℂ)) e0
      e0.surjective).trans hfield0
  have hz (z : Subgroup.center N) : beta (e (z, 1)) = epsilon z :=
    (hbeta (z, 1)).trans (hz0 z)
  let d : M := e (1, torusGenerator c, 1)
  have hd : (d : Ambient phi) = SemidirectProduct.inl
      (iota (FiniteFieldMatrixCarrier.torus basis c)) := by
    change SemidirectProduct.inl (centralProduct iota basis c _) = _
    change SemidirectProduct.inl (1 * iota (FiniteFieldMatrixCarrier.embedding basis (c, 1))) = _
    rw [one_mul]
    rfl
  have hbd : (beta d : ℂ) = CanonicalCyclicExtension.primitiveRoot B := by
    exact congrArg (fun z : ℂˣ => (z : ℂ)) ((hbeta _).trans hd0)
  have hC_le : Subgroup.centralizer ((normal phi : Subgroup (Ambient phi)) :
      Set (Ambient phi)) ≤ M := by
    rw [hcentralizer]
    rintro _ ⟨z, hzmem, rfl⟩
    exact ⟨(⟨z, hzmem⟩, 1), by simp [ambientProduct, centralProduct]⟩
  have hperiod : phi ^ (2 ^ a * m) = 1 := by
    rw [← horder]
    exact pow_orderOf_eq_one phi
  have hlifts (j : Fin (2 ^ a)) : ∃ h : Ambient phi,
      h.right = generatorAut phi ∧
      h ^ (2 ^ a * m) = SemidirectProduct.inl
        (iota (FiniteFieldMatrixCarrier.torus basis c) ^ (m * (j : ℕ))) ∧
      h ∈ Subgroup.centralizer (M : Set (Ambient phi)) := by
    simpa only [M, ambientProduct, MonoidHom.range_comp] using
      original_torus_lift iota basis phi inc hinc Frob (2 ^ a * m) hphi hfixed
        T hstable hLang c hcT hTu hC hU (automorphism_fixes_center phi hZ)
        hperiod (m * (j : ℕ))
  choose lift hliftRight hliftPower hliftCentral using hlifts
  let family : ∀ j : Fin (2 ^ a), CyclicNormMatching.Candidate (normal phi)
      (fieldGenerator phi) a B m p j := fun j =>
    { subgroup := M
      proper := ambientProduct_proper iota basis phi c hnoncomm
      beta := beta
      field := hfield
      central := d
      lift := lift j
      lift_quotient := by
        apply (quotientEquiv phi).injective
        exact hliftRight j
      lift_centralizes := hliftCentral j
      power := by rw [hd, ← map_pow]; exact hliftPower j
      beta_central := hbd
      centralizer_le := hC_le }
  let R := (hBrauer.realise X.val.realization).representation
  have hscalar (j : Fin (2 ^ a)) (z : Subgroup.centralizer ((normal phi :
      Subgroup (Ambient phi)) : Set (Ambient phi))) (v : Fin X.val.realization.degree →
        cyclotomicClosure) : R z v =
      (LinearCharacterGalois.closure (family j).beta
        ⟨(z : Ambient phi), (family j).centralizer_le z.property⟩ : cyclotomicClosure) • v := by
    obtain ⟨w, hw, he⟩ := (show (z : Ambient phi) ∈
        (Subgroup.center N).map (SemidirectProduct.inl : N →* Ambient phi) by
      rw [← hcentralizer]; exact z.property)
    let w0 : Subgroup.center N := ⟨w, hw⟩
    have hez : centralInl phi w0 = z := Subtype.ext he
    have hem : e (w0, 1) = ⟨(z : Ambient phi), hC_le z.property⟩ := by
      apply Subtype.ext
      change SemidirectProduct.inl (centralProduct iota basis c (w0, 1)) = (z : Ambient phi)
      have hval : centralProduct iota basis c (w0, 1) = (w0 : N) := by
        simpa only [zpow_zero, mul_one, Prod.mk_one_one] using (centralProduct_powers iota basis c w0 0 0)
      exact (congrArg (SemidirectProduct.inl : N →* Ambient phi) hval).trans he
    have hb : beta ⟨(z : Ambient phi), hC_le z.property⟩ =
        CentralizerScalar.character (normal phi) S z := by
      rw [← hem, hz]
      change CentralizerScalar.character (normal phi) S (centralInl phi w0) = _
      rw [hez]
    have hs : S z =
        ((LinearCharacterGalois.closure beta ⟨(z : Ambient phi), hC_le z.property⟩ :
          cyclotomicClosure) : ℂ) • (1 : Module.End ℂ (Fin X.val.realization.degree → ℂ)) := by
      rw [LinearCharacterGalois.closure_coe, hb]
      exact CentralizerScalar.representation_eq_scalar (normal phi) S z
    have hr := OrdinaryFixedRealizationR2.scalar X.val.realization hBrauer
      (z : Ambient phi) (LinearCharacterGalois.closure beta
        ⟨(z : Ambient phi), hC_le z.property⟩) hs
    exact (LinearMap.congr_fun hr v).trans (by simp [family])
  obtain ⟨j, P, hPf, hPr, hPR, hPl, hPL, hInt⟩ :=
    CyclicNormMatching.exists_matched_pair (normal phi) rho X hBrauer R
      (fun g => ((hBrauer.realise X.val.realization).affords g).trans
        (congrFun X.val.realization_character g))
      (fieldGenerator phi) a B m p (complement phi)
      ((fieldGenerator_order phi).trans horder) hfour hp hcoprime
      hX hvalues family hscalar
  refine ⟨ambientProduct_proper iota basis phi c hnoncomm, beta, hfield,
    congrArg (fun z : ℂˣ => (z : ℂ)) ((hbeta _).trans hd0),
    congrArg (fun z : ℂˣ => (z : ℂ)) ((hbeta _).trans hu0), ?_,
    j, lift j, hliftRight j, hliftPower j,
    (family j).line (complement phi) ((fieldGenerator_order phi).trans horder),
    (family j).line_subgroup (complement phi) ((fieldGenerator_order phi).trans horder),
    ?_, P, hPf, hPr, hPR, hPl, hPL, hInt⟩
  · intro z hzmem
    have hem : e (z, 1) = ⟨SemidirectProduct.inl (z : N), hzmem⟩ := by
      apply Subtype.ext
      change SemidirectProduct.inl (centralProduct iota basis c (z, 1)) = _
      apply congrArg (SemidirectProduct.inl : N →* Ambient phi)
      simpa only [zpow_zero, mul_one, Prod.mk_one_one] using (centralProduct_powers iota basis c z 0 0)
    rw [← hem, hz]
    change (CentralizerScalar.character (normal phi) S (centralInl phi z) : ℂ) = _
    have h := CentralizerScalar.normalized_trace (normal phi) S (centralInl phi z)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    have hdim : (X.val.realization.degree : ℂ) = X 1 :=
      X.val.realization.character_one.symm.trans (congrFun X.val.realization_character 1)
    exact h.symm.trans (by
      rw [hdim]
      exact congrArg (fun w : ℂ => w / X 1)
        (congrFun X.val.realization_character (SemidirectProduct.inl (z : N))))
  · rw [(family j).line_lift]
    apply Units.ext
    rfl

end Matching

private instance torusOrder_neZero (p : ℕ) : NeZero (PrimeFieldMatrixCarrier.torusOrder p) :=
  ⟨(PrimeFieldMatrixCarrier.torusOrder_pos p).ne'⟩

/-- Original odd-E7 attachment. The finite/algebraic squares identify the same
chosen basis and literal blocks. All carrier, centralizer, norm, line and
matching data are constructed here. The two bounds on the supplied X are
exactly the hypotheses of the original proposition. -/
theorem original_inner_field
    [Finite F] [Finite L] [Finite N]
    {K G T0 QN : Type*} [Field K] [Group G] [CommGroup T0] [Group QN]
    (p a m : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
    (hF : Nat.card F = p) (hL : Nat.card L = p ^ 2)
    (hker : iota.ker = MatrixSignQuotient.signs F)
    (hnoncomm : ¬ IsMulCommutative N) (hZ : Nat.card (Subgroup.center N) = 2)
    (phi : MulAut N) (inc : N →* G) (hinc : Function.Injective inc)
    (Frob : G →* G) (hphi : ∀ n, inc (phi n) = Frob (inc n))
    (hfixed : ∀ x : G, Frob^[2 ^ a * m] x = x → ∃ n : N, inc n = x)
    (k : F →+* K) (sigma : K →+* K) (hsigma : ∀ x, sigma x = x ^ p)
    (jK : SpecialLinearGroup MatrixSignQuotient.I K →* G)
    (hbase : ∀ A, inc (iota A) = jK (SpecialLinearGroup.map k A))
    (hFrob : ∀ A, Frob (jK A) = jK (SpecialLinearGroup.map sigma A))
    (reg : T0 →* Matrix.GeneralLinearGroup (Fin 2) K) (s : Lˣ →* T0)
    (hTbase : ∀ c, torusImageMap jK reg (s c) =
      inc (iota (FiniteFieldMatrixCarrier.torus basis c)))
    (hUbase : jK (MatrixNormCarrier.additive (ι := Fin 2) (Multiplicative.ofAdd (1 : K))) =
      inc (iota (FiniteFieldMatrixCarrier.unipotent basis)))
    (F0 : T0 →* T0)
    (hTFrob : ∀ t, Frob (torusImageMap jK reg t) = torusImageMap jK reg (F0 t))
    (hLang0 : ∀ t : T0, ∃ b : T0, b⁻¹ * F0^[2 ^ a * m] b = t)
    (pi : N →* QN) (hpi : Function.Surjective pi)
    (psi : Subgroup.zpowers phi →* MulAut QN)
    (hquotient : ∀ (q : Subgroup.zpowers phi) n, pi ((q : MulAut N) n) = psi q (pi n))
    (houter : ∀ q, psi q ∈ (MulAut.conj : QN →* MulAut QN).range → q = 1)
    (hquotientOrder : orderOf (psi (generatorAut phi)) = 2 ^ a * m)
    (rho0 : OrdinaryIrreducibleCharacter N)
    (X : CharacterExtensions (normal phi)
      (Irr.ofOrdinary (rho0.pullbackOfEquiv (normalEquiv phi).symm)))
    (hBrauer : BrauerRealisationInput (Ambient phi))
    (hX : X.val.field ≤ cyclotomicField (PrimeFieldMatrixCarrier.torusOrder p * 2 ^ a * p))
    (hvalues : ∀ b : (normal phi ⊔ Subgroup.zpowers (fieldGenerator phi ^ (2 ^ a)) :
      Subgroup (Ambient phi)), X (b : Ambient phi) ∈
        cyclotomicField (PrimeFieldMatrixCarrier.torusOrder p * p)) :
    let B := PrimeFieldMatrixCarrier.torusOrder p
    let R := (hBrauer.realise X.val.realization).representation
    ∃ c : Lˣ, orderOf c = B ∧
      let M := (ambientProduct iota basis phi c).range
      M < normal phi ∧
      ∃ beta : M →* ℂˣ,
        characterField (fun x => (beta x : ℂ)) = cyclotomicField (B * p) ∧
        (beta (productTorus iota basis phi c) : ℂ) =
          Complex.exp (2 * Real.pi * Complex.I / B) ∧
        (beta (productUnipotent iota basis phi c) : ℂ) =
          Complex.exp (2 * Real.pi * Complex.I / p) ∧
        (∀ z : Subgroup.center N, ∀ hz : SemidirectProduct.inl (z : N) ∈ M,
          (beta ⟨SemidirectProduct.inl (z : N), hz⟩ : ℂ) =
            X (SemidirectProduct.inl (z : N)) / X 1) ∧
        ∃ j : Fin (2 ^ a), ∃ h : Ambient phi,
          h.right = generatorAut phi ∧
          h ^ (2 ^ a * m) = SemidirectProduct.inl
            (iota (FiniteFieldMatrixCarrier.torus basis c) ^ (m * (j : ℕ))) ∧
          ∃ Y : CyclicNormCarrier.carrier M h →* ℂˣ,
            (∀ x : M, Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier M h) x) = beta x) ∧
            Y (CyclicNormCarrier.generator M h) = standardUnit (B * 2 ^ a) ^ (j : ℕ) ∧
          ∃ P : CyclotomicMatchedPairData (normal phi) (CyclicNormCarrier.carrier M h)
              (rho0.pullbackOfEquiv (normalEquiv phi).symm) (conjugationImage (normal phi)),
            P.alpha.field = cyclotomicField (B * p) ∧
            P.upperDimension = X.val.realization.degree ∧ HEq P.upper R ∧
            P.lowerDimension = 1 ∧
            HEq P.lower (CyclotomicLinearCharacter.representation Y) ∧
            normal phi ⊓ CyclicNormCarrier.carrier M h = M := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  let B := PrimeFieldMatrixCarrier.torusOrder p
  have h2 : (2 : F) ≠ 0 := by
    intro he
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp he
    have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one
    rw [hp2] at hodd
    exact (by decide : ¬Odd (2 : ℕ)) hodd
  have hfour : 4 ∣ B := by
    unfold B PrimeFieldMatrixCarrier.torusOrder
    split_ifs <;> decide
  have hcoprime : B.Coprime p := torusOrder_coprime p hp hodd
  obtain ⟨c, hc⟩ := FiniteFieldNormLine.exists_unit_order L
    (by simpa only [hL] using PrimeFieldMatrixCarrier.torusOrder_dvd p hp hodd)
  have hpsi : Function.Injective psi := by
    apply (injective_iff_map_eq_one psi).mpr
    intro q hq
    exact houter q ⟨1, (map_one (MulAut.conj : QN →* MulAut QN)).trans hq.symm⟩
  have horder : orderOf phi = 2 ^ a * m :=
    (orderOf_injective (Subgroup.zpowers phi).subtype Subtype.val_injective
      (generatorAut phi)).trans
        ((orderOf_injective psi hpsi (generatorAut phi)).symm.trans hquotientOrder)
  have hcentralizer : Subgroup.centralizer ((normal phi : Subgroup (Ambient phi)) :
      Set (Ambient phi)) = (Subgroup.center N).map
        (SemidirectProduct.inl : N →* Ambient phi) := by
    simpa only [SemidirectProduct.range_inl_eq_ker_rightHom, normal] using
      OuterSemidirectCentralizerR38.centralizer_normal (Subgroup.zpowers phi).subtype
        (outer_action_of_surjective_quotient pi hpi (Subgroup.zpowers phi).subtype
          psi hquotient houter)
  let T := (torusImageMap jK reg).range
  letI : IsMulCommutative T := torusImage_commutative jK reg
  have hcT : inc (iota (FiniteFieldMatrixCarrier.torus basis c)) ∈ T :=
    ⟨s c, hTbase c⟩
  have hC := prime_matrix_fixed iota p hF k sigma hsigma jK Frob phi inc hinc
    hphi hbase hFrob (FiniteFieldMatrixCarrier.torus basis c)
  have hU := prime_matrix_fixed iota p hF k sigma hsigma jK Frob phi inc hinc
    hphi hbase hFrob (FiniteFieldMatrixCarrier.unipotent basis)
  refine ⟨c, hc, ?_⟩
  exact matching_from_same_torus iota basis phi inc hinc Frob a B m p hphi hfixed
    T (torusImage_stable jK reg Frob F0 hTFrob)
    (torusImage_lang jK reg Frob F0 hTFrob (2 ^ a * m) hLang0)
    hker h2 hnoncomm hZ horder hfour hodd hcoprime hcentralizer c hc hcT
    (torusImage_centralizes jK reg _ hUbase) hC hU
    (rho0.pullbackOfEquiv (normalEquiv phi).symm) X hBrauer hX hvalues

end Feit.SourceE7InnerFieldCarrierR38
