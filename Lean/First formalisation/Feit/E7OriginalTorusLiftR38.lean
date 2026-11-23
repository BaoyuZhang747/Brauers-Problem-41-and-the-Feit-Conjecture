import Feit.E7OriginalProductLineR38
import Feit.LangNormCarrier
import Feit.CyclicAutomorphismAmbient

/-! Same-coordinate torus image and literal Lang lift for every field
exponent. Norm, fixedness and centralization are derived; the finite
model and torus Lang input remain explicit. -/

noncomputable section
namespace Feit.E7OriginalTorusLiftR38
open Matrix CyclicAutomorphismAmbient E7OriginalProductLineR38

variable {F L N : Type*} [Field F] [Field L] [Algebra F L] [Group N]
  (iota : SpecialLinearGroup MatrixSignQuotient.I F →* N)
  (basis : Module.Basis (Fin 2) F L)

section Torus

variable {G : Type*} [Group G]
  (phi : MulAut N) (inc : N →* G) (hinc : Function.Injective inc)
  (Frob : G →* G) (f : ℕ)
  (hphi : ∀ n : N, inc (phi n) = Frob (inc n))
  (hfixed : ∀ x : G, Frob^[f] x = x → ∃ n : N, inc n = x)
  (T : Subgroup G) [IsMulCommutative T]
  (hstable : ∀ x ∈ T, Frob x ∈ T)
  (hLang : ∀ t : T, ∃ b : T, (b : G)⁻¹ * Frob^[f] b = t)

include hinc hphi hfixed hstable hLang in
/-- Literal torus Lang supplies the lift for the same displayed C and U.
The fixed-point and Frobenius hypotheses are original structural maps;
neither the desired power nor a matching Candidate is an input. -/
theorem original_torus_lift (c : Lˣ)
    (hcT : inc (iota (FiniteFieldMatrixCarrier.torus basis c)) ∈ T)
    (hTu : ∀ t ∈ T, Commute t (inc (iota (FiniteFieldMatrixCarrier.unipotent basis))))
    (hC : phi (iota (FiniteFieldMatrixCarrier.torus basis c)) =
      iota (FiniteFieldMatrixCarrier.torus basis c))
    (hU : phi (iota (FiniteFieldMatrixCarrier.unipotent basis)) =
      iota (FiniteFieldMatrixCarrier.unipotent basis))
    (hZ : ∀ z : Subgroup.center N, phi z = z)
    (hperiod : phi ^ f = 1) (k : ℕ) :
    ∃ h : Ambient phi,
      h.right = generatorAut phi ∧
      h ^ f = SemidirectProduct.inl
        (iota (FiniteFieldMatrixCarrier.torus basis c) ^ k) ∧
      h ∈ Subgroup.centralizer
        (((centralProduct iota basis c).range.map
          (SemidirectProduct.inl : N →* Ambient phi)) : Set (Ambient phi)) := by
  let d := iota (FiniteFieldMatrixCarrier.torus basis c)
  let u := iota (FiniteFieldMatrixCarrier.unipotent basis)
  let target : T := ⟨inc d ^ k, T.pow_mem hcT k⟩
  obtain ⟨b, hb⟩ := hLang target⁻¹
  have hb' : (b : G)⁻¹ * Frob^[f] b = (inc d ^ k)⁻¹ := hb
  let g := LangNormCarrier.lift Frob (b : G)
  have hdF : Frob (inc d) = inc d := (hphi d).symm.trans (congrArg inc hC)
  have hgfix : Frob^[f] g = g :=
    LangNormCarrier.lift_fixed Frob f b (inc d ^ k) hb'
      (by rw [map_pow, hdF])
  obtain ⟨v, hv⟩ := hfixed g hgfix
  have hgT : g ∈ T := T.mul_mem b.property (T.inv_mem (hstable b b.property))
  have hbc : Commute (b : G) (inc d ^ k) := by
    exact Subgroup.mul_comm_of_mem_isMulCommutative T b.property target.property
  have hnorm : LangNormCarrier.twistedProduct Frob (inc v) f = inc d ^ k := by
    rw [hv]
    exact LangNormCarrier.norm_lift_of_commute Frob f b (inc d ^ k) hb' hbc
  have hvd : Commute v d := by
    apply hinc
    simpa only [map_mul, hv] using
      (Subgroup.mul_comm_of_mem_isMulCommutative T hgT hcT)
  have hvu : Commute v u := by
    apply hinc
    simpa only [map_mul, hv] using (hTu g hgT).eq
  let h : Ambient phi := ⟨v, generatorAut phi⟩
  refine ⟨h, rfl, ?_, ?_⟩
  · apply SemidirectProduct.ext
    · apply hinc
      have hp := LangNormCarrier.semidirect_power_left Frob
        (Subgroup.zpowers phi).subtype inc (generatorAut phi) hphi v f
      exact hp.trans (hnorm.trans (map_pow inc d k).symm)
    · change (SemidirectProduct.rightHom : Ambient phi →* Subgroup.zpowers phi)
        (h ^ f) = 1
      rw [map_pow]
      apply Subtype.ext
      exact hperiod
  · apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨x, ⟨y, rfl⟩, rfl⟩
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp y.2.1.property
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp y.2.2.property
    have hy : y = (y.1, torusGenerator c ^ r, unipotentGenerator (F := F) ^ s) := by
      exact Prod.ext rfl (Prod.ext (Subtype.ext hr.symm) (Subtype.ext hs.symm))
    rw [hy, centralProduct_powers]
    have hphiY : phi ((y.1 : N) * (d ^ r * u ^ s)) = (y.1 : N) * (d ^ r * u ^ s) := by
      rw [map_mul, map_mul, map_zpow, map_zpow, hZ y.1, hC, hU]
    have hvY : Commute v ((y.1 : N) * (d ^ r * u ^ s)) :=
      (show Commute v (y.1 : N) from Subgroup.mem_center_iff.mp y.1.property v).mul_right
        ((hvd.zpow_right r).mul_right (hvu.zpow_right s))
    apply SemidirectProduct.ext
    · change (y.1 : N) * (d ^ r * u ^ s) * v =
        v * phi ((y.1 : N) * (d ^ r * u ^ s))
      rw [hphiY]
      exact hvY.eq.symm
    · simp only [← map_zpow, SemidirectProduct.mul_right,
        SemidirectProduct.right_inl, one_mul, mul_one]

end Torus

section TorusImage

variable {K T0 G : Type*} [Field K] [CommGroup T0] [Group G]
  (jK : SpecialLinearGroup MatrixSignQuotient.I K →* G)
  (reg : T0 →* Matrix.GeneralLinearGroup (Fin 2) K)

def torusImageMap : T0 →* G := jK.comp (MatrixNormCarrier.torus.comp reg)

theorem torusImage_commutative : IsMulCommutative (torusImageMap jK reg).range := by
  refine ⟨⟨fun x y => ?_⟩⟩
  apply Subtype.ext
  obtain ⟨s, hs⟩ := x.property
  obtain ⟨t, ht⟩ := y.property
  change (x : G) * (y : G) = (y : G) * (x : G)
  rw [← hs, ← ht, ← map_mul, ← map_mul, mul_comm s t]

theorem torusImage_centralizes (u : G)
    (hu : jK (MatrixNormCarrier.additive (ι := Fin 2) (Multiplicative.ofAdd (1 : K))) = u) :
    ∀ t ∈ (torusImageMap jK reg).range, Commute t u := by
  rintro _ ⟨s, rfl⟩
  rw [← hu]
  exact (MatrixNormCarrier.commute (reg s) (Multiplicative.ofAdd (1 : K))).map jK

theorem torusImage_stable (Frob : G →* G) (F0 : T0 →* T0)
    (hF : ∀ t, Frob (torusImageMap jK reg t) = torusImageMap jK reg (F0 t)) :
    ∀ x ∈ (torusImageMap jK reg).range, Frob x ∈ (torusImageMap jK reg).range := by
  rintro _ ⟨t, rfl⟩
  exact ⟨F0 t, (hF t).symm⟩

theorem torusImage_lang (Frob : G →* G) (F0 : T0 →* T0)
    (hF : ∀ t, Frob (torusImageMap jK reg t) = torusImageMap jK reg (F0 t))
    (f : ℕ) (hLang0 : ∀ t : T0, ∃ b : T0, b⁻¹ * F0^[f] b = t) :
    ∀ t : (torusImageMap jK reg).range,
      ∃ b : (torusImageMap jK reg).range, (b : G)⁻¹ * Frob^[f] b = t := by
  have hit (n : ℕ) (t : T0) : torusImageMap jK reg (F0^[n] t) =
      Frob^[n] (torusImageMap jK reg t) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hF, ih]
  intro t
  obtain ⟨s, hs⟩ := t.property
  obtain ⟨b, hb⟩ := hLang0 s
  refine ⟨⟨torusImageMap jK reg b, ⟨b, rfl⟩⟩, ?_⟩
  change (torusImageMap jK reg b)⁻¹ * Frob^[f] (torusImageMap jK reg b) = (t : G)
  rw [← hit, ← map_inv, ← map_mul, hb, hs]

end TorusImage

theorem prime_matrix_fixed [Finite F] {K G : Type*} [Field K] [Group G]
    (p : ℕ) (hF : Nat.card F = p) (k : F →+* K) (sigma : K →+* K)
    (hsigma : ∀ x : K, sigma x = x ^ p)
    (jK : SpecialLinearGroup MatrixSignQuotient.I K →* G)
    (Frob : G →* G) (phi : MulAut N) (inc : N →* G)
    (hinc : Function.Injective inc)
    (hphi : ∀ n, inc (phi n) = Frob (inc n))
    (hbase : ∀ A, inc (iota A) = jK (SpecialLinearGroup.map k A))
    (hFrob : ∀ A, Frob (jK A) = jK (SpecialLinearGroup.map sigma A))
    (A : SpecialLinearGroup MatrixSignQuotient.I F) : phi (iota A) = iota A := by
  letI := Fintype.ofFinite F
  have hf (x : F) : x ^ p = x := by
    simpa only [← Nat.card_eq_fintype_card, hF] using FiniteField.pow_card x
  have hmat : SpecialLinearGroup.map sigma (SpecialLinearGroup.map k A) =
      SpecialLinearGroup.map k A := by
    apply Subtype.ext
    ext i j
    change sigma (k (A i j)) = k (A i j)
    rw [hsigma, ← map_pow, hf]
  apply hinc
  calc
    inc (phi (iota A)) = Frob (inc (iota A)) := hphi _
    _ = Frob (jK (SpecialLinearGroup.map k A)) := congrArg Frob (hbase A)
    _ = jK (SpecialLinearGroup.map sigma (SpecialLinearGroup.map k A)) := hFrob _
    _ = jK (SpecialLinearGroup.map k A) := congrArg jK hmat
    _ = inc (iota A) := (hbase A).symm

end Feit.E7OriginalTorusLiftR38
