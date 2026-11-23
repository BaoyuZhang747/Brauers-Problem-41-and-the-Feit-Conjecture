import Feit.CyclicLiftCorrectedCarrierR14

/-! When the original representative is one and the moved radical is the
original radical, the existing corrected operator is the literal field
transport. The original source extension and its carrier are retained. -/
noncomputable section
namespace Feit.CyclicLiftIdentityCorrectionR24
open ParabolicLeviProjectionR13 (inflate)
open CyclicLiftCorrectedCarrierR14
open CyclicLiftSourceTransportR14 (action sourceUnit raw)
open CyclicLiftGeometryR14 (lift)
open RadicalAverageProductCompositionR14 (average)

variable {K S V : Type*} [Field K] [CharZero K] [Group S] [Fintype S]
  [AddCommGroup V] [Module K V]
  (L P U Q W : Subgroup S)
  (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
  [(U.subgroupOf P).Normal]
  (hLQ : L ≤ Q) (hWQ : W ≤ Q) (hdis' : L ⊓ W = ⊥)
  (hfactor' : ∀ q : Q, ∃ l : L, ∃ w : W, (q : S) = l * w)
  [(W.subgroupOf Q).Normal] (rho : Representation K L V)
  (phi : MulAut S) (n : S)
  (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set S))
  (Xi : Representation K (CyclicLiftQuotientR14.carrier phi L n) V)
  (hext : ∀ l : L, Xi (CyclicLiftSourceTransportR14.lowerHom phi L n l) = rho l)
  (hPQ : P.map (action phi (lift phi n)).toMonoidHom = Q)
  (hUW : ∀ x ∈ U, action phi (lift phi n) x ∈ W)

local notation "RP" => Representation.coind P.subtype
  (inflate P L U hLP hUP hdis hfactor rho)
local notation "CP" => Representation.coindV P.subtype
  (inflate P L U hLP hUP hdis hfactor rho)
local notation "J" => averaged L P U Q W hLP hUP hdis hfactor
  hLQ hWQ hdis' hfactor' rho phi n hL hn Xi hext hPQ hUW

theorem corrected_value_of_identity (hnone : n = 1) (hWU : W = U) (f : CP) :
    (corrected L P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor'
      rho phi n hL hn Xi hext hPQ hUW 1 f).val =
      RadicalSemilinearReturnR13.transport phi (sourceUnit phi L n Xi).val f.val := by
  have hraw : average (K := K) U (raw phi L n Xi f.val) = raw phi L n Xi f.val := by
    apply RadicalThetaReductionR14.average_fixed
    · intro u x
      exact raw_left_invariant L P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor'
        rho phi n hL hn Xi hext hPQ hUW f
        ⟨u, by simpa only [hWU] using u.property⟩ x
    · exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hJ : (J 1 f).val = raw phi L n Xi f.val := by
    rw [averaged_value]
    simpa only [Rat.cast_one, one_smul] using hraw
  have hRP : RP n⁻¹ = 1 := by rw [hnone, inv_one, map_one]
  change (RP n⁻¹ (J 1 f)).val = _
  rw [hRP]
  change (J 1 f).val = _
  rw [hJ]
  have ha : action phi (lift phi n) = phi := by
    rw [CyclicLiftSourceTransportR14.action_lift]
    apply MulEquiv.ext
    intro x
    change n * phi x * n⁻¹ = phi x
    rw [hnone, one_mul, inv_one, mul_one]
  unfold raw
  rw [ha]

end Feit.CyclicLiftIdentityCorrectionR24
