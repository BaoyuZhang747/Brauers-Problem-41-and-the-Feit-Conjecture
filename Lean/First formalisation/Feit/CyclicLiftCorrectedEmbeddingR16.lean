import Feit.CarterThetaCoefficientEmbeddingR16
import Feit.CoinducedCoefficientEmbeddingR13
import Feit.CyclicLiftCorrectedCarrierR14

/-! Faithful coefficient inclusion on the actual original coinduced carrier.
The same lower representation and whole lift extension are mapped entrywise;
the corrected operator and its powers commute with that inclusion. -/
noncomputable section
namespace Feit.CyclicLiftCorrectedEmbeddingR16
open ParabolicLeviProjectionR13 (inflate)
open CyclicLiftSourceTransportR14 (action sourceUnit lowerHom)
open CyclicLiftGeometryR14 (lift)
open CarterThetaCoefficientEmbeddingR16 (mapFunction)

variable {K F S I : Type*} [Field K] [Field F] [Algebra K F]
  [CharZero K] [CharZero F] [Group S] [Fintype S]
  [Fintype I] [DecidableEq I]
  (L P U Q W : Subgroup S)
  (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
  [(U.subgroupOf P).Normal]
  (hLQ : L ≤ Q) (hWQ : W ≤ Q) (hdis' : L ⊓ W = ⊥)
  (hfactor' : ∀ q : Q, ∃ l : L, ∃ w : W, (q : S) = l * w)
  [(W.subgroupOf Q).Normal] (ρ : Representation K L (I → K))

local notation "ρF" => coordinateScalarExtension (algebraMap K F) ρ
local notation "ρP" => inflate P L U hLP hUP hdis hfactor ρ
local notation "ρPF" => inflate P L U hLP hUP hdis hfactor ρF
local notation "CP" => Representation.coindV P.subtype ρP
local notation "CPF" => Representation.coindV P.subtype ρPF

def embed (f : CP) : CPF := CoinducedCoefficientEmbeddingR13.embed P ρP f

local notation "ι" => embed (F := F) L P U hLP hUP hdis hfactor ρ

theorem embed_injective : Function.Injective ι :=
  CoinducedCoefficientEmbeddingR13.embed_injective P ρP

variable (phi : MulAut S) (n : S)
  (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set S))
  (Ξ : Representation K (CyclicLiftQuotientR14.carrier phi L n) (I → K))
  (hext : ∀ l : L, Ξ (lowerHom phi L n l) = ρ l)
  (hPQ : P.map (action phi (lift phi n)).toMonoidHom = Q)
  (hUW : ∀ x ∈ U, action phi (lift phi n) x ∈ W)

local notation "ΞF" => coordinateScalarExtension (algebraMap K F) Ξ

include hext in
theorem mapped_hext (l : L) : ΞF (lowerHom phi L n l) = ρF l := by
  change Matrix.toLin' ((LinearMap.toMatrix' (Ξ (lowerHom phi L n l))).map
      (algebraMap K F)) = _
  rw [hext]
  rfl

local notation "DK" => CyclicLiftCorrectedCarrierR14.corrected
  L P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor'
  ρ phi n hL hn Ξ hext hPQ hUW
local notation "DF" => CyclicLiftCorrectedCarrierR14.corrected
  L P U Q W hLP hUP hdis hfactor hLQ hWQ hdis' hfactor'
  ρF phi n hL hn ΞF (mapped_hext (F := F) L ρ phi n Ξ hext) hPQ hUW

theorem corrected_embed (s : ℚ) (f : CP) : ι (DK s f) = DF s (ι f) := by
  apply Subtype.ext
  change mapFunction (F := F) (DK s f).val = (DF s (ι f)).val
  rw [CyclicLiftCorrectedCarrierR14.corrected_value,
    CyclicLiftCorrectedCarrierR14.corrected_value]
  exact CarterThetaCoefficientEmbeddingR16.formula_map U n s phi
    (sourceUnit phi L n Ξ).val f.val

theorem corrected_pow_embed (s : ℚ) (r : ℕ) (f : CP) :
    ι ((DK s ^ r) f) = (DF s ^ r) (ι f) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [pow_succ', Module.End.mul_apply]
    rw [corrected_embed, ih]

theorem period_reflect (s : ℚ) (r : ℕ) (hperiod : DF s ^ r = 1) :
    DK s ^ r = 1 := by
  apply LinearMap.ext
  intro f
  apply embed_injective (F := F) L P U hLP hUP hdis hfactor ρ
  rw [corrected_pow_embed, hperiod]
  rfl

end Feit.CyclicLiftCorrectedEmbeddingR16
