import Feit.E7OriginalTorusLiftR38

/-! The toral-eight carrier needs the joint torus/unipotent value even when
the characteristic divides the field degree. Reuse the existing Lang norm
and semidirect-power engines on the actual connected commutative T times Ga
point subgroup. No norm-surjectivity or prescribed lift-power is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OriginalJointProductLiftR54
open Matrix CyclicAutomorphismAmbient E7OriginalProductLineR38

theorem original_joint_product_lift
    {F L N G : Type} [Field F] [Field L] [Algebra F L] [Group N] [Group G]
    (iota : SpecialLinearGroup MatrixSignQuotient.I F →* N)
    (basis : Module.Basis (Fin 2) F L)
    (phi : MulAut N) (inc : N →* G) (hinc : Function.Injective inc)
    (Frob : G →* G) (f : ℕ)
    (hphi : ∀ n : N, inc (phi n) = Frob (inc n))
    (hfixed : ∀ x : G, Frob^[f] x = x → ∃ n : N, inc n = x)
    (T : Subgroup G) [IsMulCommutative T]
    (hstable : ∀ x ∈ T, Frob x ∈ T)
    (hLang : ∀ t : T, ∃ b : T, (b : G)⁻¹ * Frob^[f] b = t)
    (c : Lˣ)
    (hcT : inc (iota (FiniteFieldMatrixCarrier.torus basis c)) ∈ T)
    (huT : inc (iota (FiniteFieldMatrixCarrier.unipotent basis)) ∈ T)
    (hC : phi (iota (FiniteFieldMatrixCarrier.torus basis c)) =
      iota (FiniteFieldMatrixCarrier.torus basis c))
    (hU : phi (iota (FiniteFieldMatrixCarrier.unipotent basis)) =
      iota (FiniteFieldMatrixCarrier.unipotent basis))
    (hZ : ∀ z : Subgroup.center N, phi z = z)
    (hperiod : phi ^ f = 1) (k : ℕ) :
    ∃ h : Ambient phi,
      h.right = generatorAut phi ∧
      h ^ f = SemidirectProduct.inl
        ((iota (FiniteFieldMatrixCarrier.torus basis c) *
          iota (FiniteFieldMatrixCarrier.unipotent basis)) ^ k) ∧
      h ∈ Subgroup.centralizer
        (((centralProduct iota basis c).range.map
          (SemidirectProduct.inl : N →* Ambient phi)) : Set (Ambient phi)) := by
  let d := iota (FiniteFieldMatrixCarrier.torus basis c)
  let u := iota (FiniteFieldMatrixCarrier.unipotent basis)
  let target : T := ⟨inc (d * u) ^ k, T.pow_mem (by
    rw [map_mul]
    exact T.mul_mem hcT huT) k⟩
  obtain ⟨b, hb⟩ := hLang target⁻¹
  have hb' : (b : G)⁻¹ * Frob^[f] b = (inc (d * u) ^ k)⁻¹ := hb
  let g := LangNormCarrier.lift Frob (b : G)
  have hdF : Frob (inc d) = inc d := (hphi d).symm.trans (congrArg inc hC)
  have huF : Frob (inc u) = inc u := (hphi u).symm.trans (congrArg inc hU)
  have hgfix : Frob^[f] g = g :=
    LangNormCarrier.lift_fixed Frob f b (inc (d * u) ^ k) hb' (by
      rw [map_pow, map_mul inc, map_mul Frob, hdF, huF])
  obtain ⟨v, hv⟩ := hfixed g hgfix
  have hgT : g ∈ T := T.mul_mem b.property (T.inv_mem (hstable b b.property))
  have hbc : Commute (b : G) (inc (d * u) ^ k) :=
    Subgroup.mul_comm_of_mem_isMulCommutative T b.property target.property
  have hnorm : LangNormCarrier.twistedProduct Frob (inc v) f = inc (d * u) ^ k := by
    rw [hv]
    exact LangNormCarrier.norm_lift_of_commute Frob f b (inc (d * u) ^ k) hb' hbc
  have hvd : Commute v d := by
    apply hinc
    simpa only [map_mul, hv] using
      (Subgroup.mul_comm_of_mem_isMulCommutative T hgT hcT)
  have hvu : Commute v u := by
    apply hinc
    simpa only [map_mul, hv] using
      (Subgroup.mul_comm_of_mem_isMulCommutative T hgT huT)
  let h : Ambient phi := ⟨v, generatorAut phi⟩
  refine ⟨h, rfl, ?_, ?_⟩
  · apply SemidirectProduct.ext
    · apply hinc
      have hp := LangNormCarrier.semidirect_power_left Frob
        (Subgroup.zpowers phi).subtype inc (generatorAut phi) hphi v f
      exact hp.trans (hnorm.trans (map_pow inc (d * u) k).symm)
    · change (SemidirectProduct.rightHom : Ambient phi →* Subgroup.zpowers phi)
        (h ^ f) = 1
      rw [map_pow]
      apply Subtype.ext
      exact hperiod
  · apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨x, ⟨y, rfl⟩, rfl⟩
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp y.2.1.property
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp y.2.2.property
    have hy : y = (y.1, torusGenerator c ^ r, unipotentGenerator (F := F) ^ s) :=
      Prod.ext rfl (Prod.ext (Subtype.ext hr.symm) (Subtype.ext hs.symm))
    rw [hy, centralProduct_powers]
    have hphiY : phi ((y.1 : N) * (d ^ r * u ^ s)) =
        (y.1 : N) * (d ^ r * u ^ s) := by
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

end Feit.E7OriginalJointProductLiftR54
