import Feit.CyclicLiftQuotientR14
import Feit.CoefficientTransportPowerR14

/-! The raw source operator for the actual lift h=n*phi and a chosen
representation of H0. Its source power, moving-carrier value, right-action
power and original coefficient line are derived before any gallery normalization. -/
noncomputable section
namespace Feit.CyclicLiftSourceTransportR14
open CyclicAutomorphismAmbient (Ambient normal normalEquiv)
open CyclicLiftGeometryR14 (lift lower lift_power)
open CyclicLiftQuotientR14 (carrier generator)
open RadicalSemilinearReturnR13 (transport)

variable {K S V : Type*} [Field K] [Group S] [Fintype S]
  [AddCommGroup V] [Module K V]
  (phi : MulAut S) (L : Subgroup S) (n : S)

def action : Ambient phi →* MulAut S :=
  (MulAut.congr (normalEquiv phi).symm).toMonoidHom.comp (conjugationAction (normal phi))

theorem action_apply (a : Ambient phi) (x : S) :
    action phi a x = a.left * (a.right.val x) * a.left⁻¹ := by
  change (a * SemidirectProduct.inl x * a⁻¹).left = _
  simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, mul_assoc]

theorem action_inl (x : S) : action phi (SemidirectProduct.inl x) = MulAut.conj x := by
  apply MulEquiv.ext
  intro y
  exact action_apply phi (SemidirectProduct.inl x) y

theorem action_lift : action phi (lift phi n) = MulAut.conj n * phi := by
  apply MulEquiv.ext
  intro x
  exact action_apply phi (lift phi n) x

theorem action_power (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n) :
    action phi (lift phi n) ^ r = MulAut.conj (n ^ r) := by
  rw [← map_pow, lift_power phi n r horder hfix, action_inl]

def lowerHom : L →* carrier phi L n :=
  ((SemidirectProduct.inl : S →* Ambient phi).comp L.subtype).codRestrict
    (carrier phi L n) (fun l => Subgroup.mem_sup_left ⟨(l : S), l.property, rfl⟩)

theorem lowerHom_val (l : L) :
    (lowerHom phi L n l : Ambient phi) = SemidirectProduct.inl (l : S) := rfl

theorem generator_power (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n)
    (hpow : n ^ r ∈ L) :
    generator phi L n ^ r = lowerHom phi L n ⟨n ^ r, hpow⟩ := by
  apply Subtype.ext
  exact lift_power phi n r horder hfix

variable (Ξ : Representation K (carrier phi L n) V)

def sourceUnit : (Module.End K V)ˣ := Ξ.asGroupHom (generator phi L n)

theorem sourceUnit_val : (sourceUnit phi L n Ξ).val = Ξ (generator phi L n) := rfl

theorem source_power (ρ : Representation K L V)
    (hext : ∀ l : L, Ξ (lowerHom phi L n l) = ρ l)
    (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n) (hpow : n ^ r ∈ L) :
    (sourceUnit phi L n Ξ).val ^ r = ρ ⟨n ^ r, hpow⟩ := by
  rw [sourceUnit_val, ← map_pow, generator_power phi L n r horder hfix hpow, hext]

def raw : Module.End K (S → V) :=
  transport (action phi (lift phi n)) (sourceUnit phi L n Ξ).val

theorem raw_apply (f : S → V) (x : S) :
    raw phi L n Ξ f x = (sourceUnit phi L n Ξ).val
      (f ((MulAut.conj n * phi).symm x)) := by
  change (sourceUnit phi L n Ξ).val (f ((action phi (lift phi n)).symm x)) = _
  rw [action_lift]

theorem raw_power (P : Subgroup S) (hLP : L ≤ P)
    (ρ : Representation K L V) (ρP : Representation K P V)
    (hext : ∀ l : L, Ξ (lowerHom phi L n l) = ρ l)
    (hρP : ∀ l : L, ρP ⟨(l : S), hLP l.property⟩ = ρ l)
    (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n) (hpow : n ^ r ∈ L)
    (f : Representation.coindV P.subtype ρP) :
    (raw phi L n Ξ ^ r) f.val = (Representation.coind P.subtype ρP (n ^ r) f).val := by
  apply CoefficientTransportPowerR14.coinduced_power
    (action phi (lift phi n)) (sourceUnit phi L n Ξ).val r P ρP ⟨n ^ r, hLP hpow⟩
  · exact action_power phi n r horder hfix
  · exact (source_power phi L n Ξ ρ hext r horder hfix hpow).trans
      (hρP ⟨n ^ r, hpow⟩).symm

def movingEquiv (P Q : Subgroup S)
    (hPQ : P.map (action phi (lift phi n)).toMonoidHom = Q)
    (ρP : Representation K P V) :=
  CoefficientTransportPowerR14.movingEquiv (action phi (lift phi n)) P Q hPQ ρP
    (LinearMap.GeneralLinearGroup.toLinearEquiv (sourceUnit phi L n Ξ))

theorem movingEquiv_val (P Q : Subgroup S)
    (hPQ : P.map (action phi (lift phi n)).toMonoidHom = Q)
    (ρP : Representation K P V) (f : Representation.coindV P.subtype ρP) :
    (movingEquiv phi L n Ξ P Q hPQ ρP f).val = raw phi L n Ξ f.val := rfl

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

theorem raw_return (hL : L.map phi.toMonoidHom = L)
    (hn : n ∈ Subgroup.normalizer (L : Set S))
    (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n) (hpow : n ^ r ∈ L)
    (nu : letI := CyclicLiftQuotientR14.lowerNormal phi L n hL hn
      carrier phi L n ⧸ (lower phi L).subgroupOf (carrier phi L n) →* Kˣ)
    (γ : K ≃+* K) (A : V ≃ₛₗ[RingHomClass.toRingHom γ] V)
    (hT : letI := CyclicLiftQuotientR14.lowerNormal phi L n hL hn
      ∀ v, A ((sourceUnit phi L n Ξ).val v) =
        (nu (QuotientGroup.mk' ((lower phi L).subgroupOf (carrier phi L n))
          (generator phi L n)) : K) • (sourceUnit phi L n Ξ).val (A v))
    (f : S → V) :
    CoinducedSemilinearReturnR13.pointwise γ A (raw phi L n Ξ f) =
      (CyclicLiftQuotientR14.transportedLine phi L n hL hn r horder hfix hpow nu
        (CyclicAutomorphismAmbient.generator phi) : K) •
        raw phi L n Ξ (CoinducedSemilinearReturnR13.pointwise γ A f) := by
  letI := CyclicLiftQuotientR14.lowerNormal phi L n hL hn
  rw [CyclicLiftQuotientR14.transportedLine_generator phi L n hL hn r horder hfix hpow nu]
  exact RadicalSemilinearReturnR13.pointwise_transport γ A
    (action phi (lift phi n)) (sourceUnit phi L n Ξ).val _ hT f

end Feit.CyclicLiftSourceTransportR14
