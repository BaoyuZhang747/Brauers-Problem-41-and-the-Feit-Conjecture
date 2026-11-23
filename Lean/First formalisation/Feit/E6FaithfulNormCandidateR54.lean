import Feit.E6FaithfulLangGeometryR54
import Feit.E6FaithfulCentralProductLineR54
import Feit.CyclicNormCandidate
import Feit.CyclicLiftGeometryR14
import Feit.CyclicAutomorphismRepresentationR14
import Feit.OuterSemidirectCentralizerR38

/-! Original EF6 carrier population. The actual same Lang witness and
prescribed generator produce a norm candidate, including its literal cubic
central values. The exponent kappa is 1 in characteristic 2 and the odd
characteristic otherwise. No candidate, proper lower group, line, field,
lift power or centralizer-containment outcome is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6FaithfulNormCandidateR54
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

/-- Populate one literal candidate from the original fixed-point and Lang
data. The final central-value attachment is for the SAME beta, and is used
later with the SAME upper representation to derive shared scalars. -/
theorem exists_original_candidate
    {N X : Type} [Group N] [Fintype N] [Group X]
    [IsCyclic (Subgroup.center N)]
    (phi : MulAut N) (rho : OrdinaryIrreducibleCharacter N)
    (hfaithful : Function.Injective rho.centralCharacter)
    (hcard : Nat.card (Subgroup.center N) = 3)
    (hnoncomm : ¬ IsMulCommutative N)
    (hinvariant : ∀ n, rho.character (phi n) = rho.character n)
    (F : X →* X) (i : N →* X) (hi : Function.Injective i)
    (hcompat : ∀ n, i (phi n) = F (i n))
    (a m kappa : ℕ) [NeZero kappa]
    (horder : orderOf phi = 2 ^ a * m)
    (hfixed : ∀ x, F^[2 ^ a * m] x = x → ∃ n, i n = x)
    (a0 : N) (hFa : F (i a0) = i a0)
    (ha0 : orderOf a0 = 24 * kappa)
    (hd : Disjoint (Subgroup.center N) (Subgroup.zpowers a0))
    (houter : ∀ q : Subgroup.zpowers phi,
      q.val ∈ (MulAut.conj : N →* MulAut N).range → q = 1)
    (j : Fin (2 ^ a)) (b : X)
    (hLang : b⁻¹ * F^[2 ^ a * m] b = (i (a0 ^ (kappa * (m * (j : ℕ)))))⁻¹)
    (hbZ : ∀ z : Subgroup.center N, Commute b (i z)) :
    ∃ D : CyclicNormMatching.Candidate (normal phi) (generatorElement phi) a 24 m kappa j,
      ∃ hZ : (Subgroup.center N).map (SemidirectProduct.inl : N →* Ambient phi) ≤ D.subgroup,
        ∀ z : Subgroup.center N,
          D.beta ⟨SemidirectProduct.inl z,hZ ⟨z,z.property,rfl⟩⟩ = rho.centralCharacter z := by
  classical
  obtain ⟨c,g,hc,hg,hco,hcd,hpower,hcomm⟩ :=
    E6FaithfulLangGeometryR54.exists_same_witness phi rho hfaithful hinvariant F i hi
      hcompat (2 ^ a * m) horder hfixed a0 hFa hd kappa m (j : ℕ) b hLang hbZ
  have hl : 0 < 24 * kappa := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne kappa))
  have h3l : 3 ∣ 24 * kappa := dvd_mul_of_dvd_left (by decide) kappa
  obtain ⟨hproper,beta0,hbetaZ,hbetac,hfield⟩ :=
    E6FaithfulCentralProductLineR54.exists_original_line rho hfaithful hcard hnoncomm
      c (24 * kappa) hl (hco.trans ha0) h3l hcd
  let M0 := Subgroup.center N ⊔ Subgroup.zpowers c
  let M := CyclicLiftGeometryR14.lower phi M0
  let e : M0 ≃* M := CyclicLiftGeometryR14.lowerEquiv phi M0
  let beta : M →* ℂˣ := beta0.comp e.symm.toMonoidHom
  let c0 : M0 := ⟨c,Subgroup.mem_sup_right (Subgroup.mem_zpowers c)⟩
  let h : Ambient phi := CyclicLiftGeometryR14.lift phi g
  have he (u : M0) : beta (e u) = beta0 u := by
    simp only [beta,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]
  have hM : M < normal phi := by
    apply lt_iff_le_and_ne.mpr
    refine ⟨CyclicLiftGeometryR14.lower_le_normal phi M0,?_⟩
    intro heq
    have htop : M0 = ⊤ := by
      apply top_unique
      intro n _
      have hn : (SemidirectProduct.inl n : Ambient phi) ∈ M := by
        rw [heq]
        exact (normalEquiv phi n).property
      obtain ⟨u,hu,huv⟩ := hn
      exact SemidirectProduct.inl_injective huv ▸ hu
    exact (ne_of_lt hproper) htop
  have hbetaF : characterField (fun x => (beta x : ℂ)) = cyclotomicField (24 * kappa) := by
    change characterField ((fun u : M0 => (beta0 u : ℂ)) ∘ e.symm) = _
    rw [characterField_comp_eq_of_surjective _ _ e.symm.surjective]
    exact hfield
  have hZ : (Subgroup.center N).map (SemidirectProduct.inl : N →* Ambient phi) ≤ M := by
    rintro x ⟨z,hz,rfl⟩
    exact ⟨z,Subgroup.mem_sup_left hz,rfl⟩
  have hcent : Subgroup.centralizer (normal phi : Set (Ambient phi)) ≤ M := by
    have hn : normal phi = (SemidirectProduct.inl : N →* Ambient phi).range :=
      SemidirectProduct.range_inl_eq_ker_rightHom.symm
    rw [hn,OuterSemidirectCentralizerR38.centralizer_normal
      (Subgroup.zpowers phi).subtype houter]
    exact hZ
  let D : CyclicNormMatching.Candidate (normal phi) (generatorElement phi) a 24 m kappa j := {
    subgroup := M
    proper := hM
    beta := beta
    field := hbetaF
    central := (e c0) ^ kappa
    lift := h
    lift_quotient := CyclicLiftGeometryR14.lift_quotient phi g
    lift_centralizes := by
      apply Subgroup.mem_centralizer_iff.mpr
      rintro x ⟨u,hu,rfl⟩
      exact (hcomm ⟨u,hu⟩).eq.symm
    power := by
      change h ^ (2 ^ a * m) = ((e c0 : Ambient phi) ^ kappa) ^ (m * (j : ℕ))
      calc
        h ^ (2 ^ a * m) = SemidirectProduct.inl ((c ^ kappa) ^ (m * (j : ℕ))) := hpower
        _ = ((e c0 : Ambient phi) ^ kappa) ^ (m * (j : ℕ)) := by
          change SemidirectProduct.inl ((c ^ kappa) ^ (m * (j : ℕ))) =
            ((SemidirectProduct.inl c : Ambient phi) ^ kappa) ^ (m * (j : ℕ))
          simp only [map_pow]
    beta_central := by
      change (beta ((e c0) ^ kappa) : ℂ) = _
      rw [map_pow,Units.val_pow_eq_pow_val,he,hbetac]
      exact congrArg (fun z : cyclotomicClosure => (z : ℂ))
        (CanonicalCyclicExtension.primitiveRoot_mul_pow_right 24 kappa)
    centralizer_le := hcent }
  refine ⟨D,hZ,?_⟩
  intro z
  have hz : (⟨SemidirectProduct.inl z,hZ ⟨z,z.property,rfl⟩⟩ : M) =
      e (Subgroup.inclusion (show Subgroup.center N ≤ M0 from le_sup_left) z) :=
    Subtype.ext rfl
  change beta _ = _
  rw [hz,he]
  exact hbetaZ z

end Feit.E6FaithfulNormCandidateR54
