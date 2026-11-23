import Feit.CyclicLiftThetaPowerR14
import Feit.InflatedCarterTerminalR14

/-! At an exponent whose literal lift power belongs to the inducing Levi,
the pure field power already belongs to the original lower subgroup.
A terminal theta evaluation then identifies the SAME corrected operator
with the SAME lower representation and field pullback, without a field-period
or common-scalar hypothesis. The original caller supplies the theta theorem. -/
noncomputable section
namespace Feit.CyclicLiftPowerTerminalR23
open CyclicAutomorphismAmbient (Ambient generatorAut)
open CyclicLiftGeometryR14 (lift)
open CyclicLiftQuotientR14 (carrier generator)
open CyclicLiftSourceTransportR14 (lowerHom sourceUnit action)
open RadicalSemilinearReturnR13 (transport)
open CarterThetaCoefficientReturnR14 (rationalTheta)

variable {S : Type*} [Group S] (phi : MulAut S) (L : Subgroup S) (n : S)

theorem lift_factors_commute (hfix : phi n = n) :
    Commute (SemidirectProduct.inl n : Ambient phi)
      (SemidirectProduct.inr (generatorAut phi)) := by
  apply SemidirectProduct.ext
  · change n * 1 = 1 * phi n
    rw [mul_one, one_mul, hfix]
  · change 1 * generatorAut phi = generatorAut phi * 1
    simp only [one_mul, mul_one]

theorem lift_pow (hfix : phi n = n) (m : ℕ) :
    lift phi n ^ m = (SemidirectProduct.inl (n ^ m) : Ambient phi) *
      SemidirectProduct.inr (generatorAut phi ^ m) := by
  rw [CyclicLiftGeometryR14.lift_eq, (lift_factors_commute phi n hfix).mul_pow,
    ← map_pow (SemidirectProduct.inl : S →* Ambient phi),
    ← map_pow (SemidirectProduct.inr : Subgroup.zpowers phi →* Ambient phi)]

def purePower (m : ℕ) (hpow : n ^ m ∈ L) : carrier phi L n :=
  generator phi L n ^ m * lowerHom phi L n (⟨n ^ m, hpow⟩ : L)⁻¹

theorem purePower_val (hfix : phi n = n) (m : ℕ) (hpow : n ^ m ∈ L) :
    (purePower phi L n m hpow : Ambient phi) =
      SemidirectProduct.inr (generatorAut phi ^ m) := by
  have hc : Commute (SemidirectProduct.inl (n ^ m) : Ambient phi)
      (SemidirectProduct.inr (generatorAut phi ^ m)) := by
    simpa only [← map_pow] using (lift_factors_commute phi n hfix).pow_pow m m
  change lift phi n ^ m * SemidirectProduct.inl ((n ^ m)⁻¹) = _
  rw [lift_pow phi n hfix m, hc.eq, mul_assoc, ← map_mul,
    mul_inv_cancel, map_one, mul_one]

theorem pureField_pow_mem (hfix : phi n = n) (m : ℕ) (hpow : n ^ m ∈ L) :
    (SemidirectProduct.inr (generatorAut phi ^ m) : Ambient phi) ∈ carrier phi L n :=
  (purePower_val phi L n hfix m hpow) ▸ (purePower phi L n m hpow).property

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem purePower_apply (rho : Representation K L V)
    (Xi : Representation K (carrier phi L n) V)
    (hext : ∀ l : L, Xi (lowerHom phi L n l) = rho l)
    (m : ℕ) (hpow : n ^ m ∈ L) (v : V) :
    Xi (purePower phi L n m hpow) v =
      ((sourceUnit phi L n Xi).val ^ m) (rho (⟨n ^ m, hpow⟩ : L)⁻¹ v) := by
  change Xi (generator phi L n ^ m * lowerHom phi L n (⟨n ^ m, hpow⟩ : L)⁻¹) v = _
  rw [map_mul, map_pow, hext]
  rfl

variable [CharZero K] [Fintype S]
  (P U Q W : Subgroup S)
  (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
  [(U.subgroupOf P).Normal]
  (hLQ : L ≤ Q) (hWQ : W ≤ Q) (hdis' : L ⊓ W = ⊥)
  (hfactor' : ∀ q : Q, ∃ l : L, ∃ w : W, (q : S) = l * w)
  [(W.subgroupOf Q).Normal] (rho : Representation K L V)
  (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set S))
  (Xi : Representation K (carrier phi L n) V)
  (hext : ∀ l : L, Xi (lowerHom phi L n l) = rho l)
  (hPQ : P.map (action phi (lift phi n)).toMonoidHom = Q)
  (hUW : ∀ x ∈ U, action phi (lift phi n) x ∈ W)

local notation "CP" => Representation.coindV P.subtype
  (ParabolicLeviProjectionR13.inflate P L U hLP hUP hdis hfactor rho)
local notation "D" => CyclicLiftCorrectedCarrierR14.corrected
  L P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor'
  rho phi n hL hn Xi hext hPQ hUW

theorem corrected_pow_terminal (c : ℚ) (hU : U.map phi.toMonoidHom = U)
    (hfix : phi n = n) (m : ℕ) (hpow : n ^ m ∈ L)
    (hTheta : ∀ f : CP,
      (rationalTheta (K := K) U n c ^ m) f.val =
        RadicalAverageTranslationR14.theta (K := K) U (n ^ m) f.val)
    (f : CP) (x : S) :
    ((D c ^ m) f).val x = Xi (purePower phi L n m hpow)
      (f.val ((phi ^ m).symm x)) := by
  have hp := CyclicLiftThetaPowerR14.corrected_pow_theta
    L P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor'
    rho phi n hL hn Xi hext hPQ hUW c hU hfix m f
  have hc : Commute (rationalTheta (K := K) U n c ^ m)
      (transport (phi ^ m) ((sourceUnit phi L n Xi).val ^ m)) := by
    simpa only [CoefficientTransportPowerR14.transport_pow] using
      (CyclicLiftThetaPowerR14.rationalTheta_transport_commute
        phi (sourceUnit phi L n Xi).val U n c hU hfix).pow_pow m m
  have hm := LinearMap.congr_fun hc.eq f.val
  change (rationalTheta (K := K) U n c ^ m)
      (transport (phi ^ m) ((sourceUnit phi L n Xi).val ^ m) f.val) =
    transport (phi ^ m) ((sourceUnit phi L n Xi).val ^ m)
      ((rationalTheta (K := K) U n c ^ m) f.val) at hm
  rw [hm, hTheta f] at hp
  have hx := congrFun hp x
  change ((D c ^ m) f).val x = ((sourceUnit phi L n Xi).val ^ m)
    (RadicalAverageTranslationR14.theta (K := K) U (n ^ m) f.val
      ((phi ^ m).symm x)) at hx
  rw [InflatedCarterTerminalR14.theta_levi P L U hLP hUP hdis hfactor rho
    ⟨n ^ m, hpow⟩ f ((phi ^ m).symm x)] at hx
  exact hx.trans (purePower_apply phi L n rho Xi hext m hpow _).symm

end Feit.CyclicLiftPowerTerminalR23
