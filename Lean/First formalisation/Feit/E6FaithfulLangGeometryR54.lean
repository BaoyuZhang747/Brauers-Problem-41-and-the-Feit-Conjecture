import Feit.E6OriginalCarrierGeometryR38
import Feit.E6FaithfulOddLowerR54

/-! EF6 uses the SAME Lang witness inside the original noncommutative
algebraic group. The actual fixed-point embedding populates the conjugate
and lift in N; the original faithful central character fixes the centre.
No commuting ambient torus or sign-centre hypothesis is used. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6FaithfulLangGeometryR54
open CyclicAutomorphismAmbient

/-- Conjugation by the same algebraic witness preserves the original
central separation when that witness commutes with the embedded centre. -/
theorem conjugated_separation
    {N X : Type*} [Group N] [Group X]
    (i : N →* X) (hi : Function.Injective i) (b : X) (a0 c : N)
    (hc : i c = b * i a0 * b⁻¹)
    (hbZ : ∀ z : Subgroup.center N, Commute b (i z))
    (hd : Disjoint (Subgroup.center N) (Subgroup.zpowers a0)) :
    Disjoint (Subgroup.center N) (Subgroup.zpowers c) := by
  apply Subgroup.disjoint_def.mpr
  intro z hz hzc
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hzc
  have hconj : MulAut.conj b (i (a0 ^ k)) = i z := by
    rw [map_zpow,map_zpow]
    change (b * i a0 * b⁻¹) ^ k = i z
    rw [← hc,← map_zpow,hk]
  have hfix : MulAut.conj b (i z) = i z := by
    change b * i z * b⁻¹ = i z
    rw [(hbZ ⟨z,hz⟩).eq,mul_assoc,mul_inv_cancel,mul_one]
  have he : a0 ^ k = z := hi ((MulAut.conj b).injective (hconj.trans hfix.symm))
  exact Subgroup.disjoint_def.mp hd hz (Subgroup.mem_zpowers_iff.mpr ⟨k,he⟩)

/-- The actual fixed-point embedding and a single Lang witness produce
the same conjugated generator and semidirect lift, with its literal power
and centralization of the whole cubic-central join. -/
theorem exists_same_witness
    {N X : Type*} [Group N] [Finite N] [Group X]
    (phi : MulAut N) (rho : OrdinaryIrreducibleCharacter N)
    (hfaithful : Function.Injective rho.centralCharacter)
    (hinvariant : ∀ n, rho.character (phi n) = rho.character n)
    (F : X →* X) (i : N →* X) (hi : Function.Injective i)
    (hcompat : ∀ n, i (phi n) = F (i n))
    (f : ℕ) (horder : orderOf phi = f)
    (hfixed : ∀ x, F^[f] x = x → ∃ n, i n = x)
    (a0 : N) (hFa : F (i a0) = i a0)
    (hd : Disjoint (Subgroup.center N) (Subgroup.zpowers a0))
    (p m j : ℕ) (b : X)
    (hLang : b⁻¹ * F^[f] b = (i (a0 ^ (p * (m * j))))⁻¹)
    (hbZ : ∀ z : Subgroup.center N, Commute b (i z)) :
    ∃ c g : N,
      i c = b * i a0 * b⁻¹ ∧
      i g = LangNormCarrier.lift F b ∧
      orderOf c = orderOf a0 ∧
      Disjoint (Subgroup.center N) (Subgroup.zpowers c) ∧
      let h : Ambient phi := ⟨g,generatorAut phi⟩
      h ^ f = SemidirectProduct.inl ((c ^ p) ^ (m * j)) ∧
      (∀ u : (Subgroup.center N ⊔ Subgroup.zpowers c : Subgroup N),
        Commute h (SemidirectProduct.inl (u : N))) := by
  classical
  let k := p * (m * j)
  have hFn : F (i (a0 ^ k)) = i (a0 ^ k) := by rw [map_pow,map_pow,hFa]
  have hna : Commute (i (a0 ^ k)) (i a0) := by
    rw [map_pow]
    exact (Commute.refl (i a0)).pow_left k
  obtain ⟨c,hc⟩ := hfixed (b * i a0 * b⁻¹)
    (LangNormCarrier.conjugate_fixed F f b (i (a0 ^ k)) hLang (i a0) hFa hna)
  obtain ⟨g,hg⟩ := hfixed (LangNormCarrier.lift F b)
    (LangNormCarrier.lift_fixed F f b (i (a0 ^ k)) hLang hFn)
  have hco : orderOf c = orderOf a0 := by
    calc
      orderOf c = orderOf (i c) := (orderOf_injective i hi c).symm
      _ = orderOf (MulAut.conj b (i a0)) := congrArg orderOf hc
      _ = orderOf (i a0) := orderOf_injective (MulAut.conj b).toMonoidHom
        (MulAut.conj b).injective (i a0)
      _ = orderOf a0 := orderOf_injective i hi a0
  have hcp : i (c ^ k) = b * i (a0 ^ k) * b⁻¹ := by
    calc
      i (c ^ k) = (i c) ^ k := map_pow i c k
      _ = (MulAut.conj b (i a0)) ^ k := congrArg (fun x => x ^ k) hc
      _ = MulAut.conj b (i (a0 ^ k)) := by rw [map_pow,map_pow]
      _ = b * i (a0 ^ k) * b⁻¹ := rfl
  let h : Ambient phi := ⟨g,generatorAut phi⟩
  have hgen : generatorAut phi ^ f = 1 := by
    apply Subtype.ext
    change phi ^ f = 1
    rw [← horder]
    exact pow_orderOf_eq_one phi
  have hp : h ^ f = SemidirectProduct.inl ((c ^ p) ^ (m * j)) := by
    have he := E6OriginalCarrierGeometryR38.power F (Subgroup.zpowers phi).subtype
      i hi (generatorAut phi) hcompat f b (i (a0 ^ k)) hLang g (c ^ k) hg hcp
    simpa only [hgen,map_one,mul_one,pow_mul,k] using he
  have hhc : Commute h (SemidirectProduct.inl c) :=
    E6OriginalCarrierGeometryR38.commutes_conjugated F (Subgroup.zpowers phi).subtype
      i hi (generatorAut phi) hcompat b (i a0) hFa g c hg hc
  let C : Subgroup N := (Subgroup.centralizer ({h} : Set (Ambient phi))).comap
    (SemidirectProduct.inl : N →* Ambient phi)
  have hZC : Subgroup.center N ≤ C := by
    intro z hz
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply Eq.symm
    apply SemidirectProduct.ext
    · change g * phi z = z * g
      rw [E6FaithfulOddLowerR54.center_fixed phi rho hfaithful hinvariant ⟨z,hz⟩]
      exact Subgroup.mem_center_iff.mp hz g
    · simp only [SemidirectProduct.mul_right,SemidirectProduct.right_inl,mul_one,one_mul]
  have hcC : c ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr hhc.eq.symm
  have hMC : Subgroup.center N ⊔ Subgroup.zpowers c ≤ C :=
    sup_le hZC (Subgroup.zpowers_le.mpr hcC)
  refine ⟨c,g,hc,hg,hco,conjugated_separation i hi b a0 c hc hbZ hd,hp,?_⟩
  intro u
  exact (Subgroup.mem_centralizer_singleton_iff.mp (hMC u.property)).symm

end Feit.E6FaithfulLangGeometryR54
