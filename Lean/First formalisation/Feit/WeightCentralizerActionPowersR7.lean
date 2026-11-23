import Feit.WeightCentralizerFrobeniusPowerR6
import Feit.WeightFiberCycleR6

/-! Every power of the actual equality-weight centralizer action retains the
literal index permutation power, coefficient automorphism power and graph
parity. No Lang surjectivity or comparison of finite subfields is assumed. -/

noncomputable section
namespace Feit.WeightCentralizerActionPowersR7
open Matrix MatrixGraphFrobeniusR3 GeneralLinearWeightCentralizerR6
open WeightCentralizerSemilinearR6 WeightCentralizerFrobeniusPowerR6

def powerGraph (b : Bool) (m : ℕ) : Bool := b && decide (Odd m)

theorem powerGraph_false (m : ℕ) : powerGraph false m=false := by
  simp [powerGraph]

theorem powerGraph_even (b : Bool) (m : ℕ) (hm : Even m) :
    powerGraph b m=false := by
  have hnot : ¬ Odd m := by
    intro ho
    obtain ⟨a,ha⟩ := hm
    obtain ⟨c,hc⟩ := ho
    omega
  simp [powerGraph,hnot]

theorem powerGraph_odd (b : Bool) (m : ℕ) (hm : Odd m) :
    powerGraph b m=b := by
  simp [powerGraph,hm]

variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

def coefficientsHom : (L ≃+* L) →* MulAut (GeneralLinearGroup I L) where
  toFun := coefficients
  map_one' := by
    apply MulEquiv.ext
    intro g
    apply Units.ext
    rfl
  map_mul' f g := by
    apply MulEquiv.ext
    intro x
    apply Units.ext
    rfl

theorem coefficients_power (f : L ≃+* L) (m : ℕ) :
    (coefficients (I:=I) f)^m=coefficients (f^m) :=
  (map_pow (coefficientsHom I L) f m).symm

theorem reindex_power (e : Equiv.Perm I) (m : ℕ) :
    (reindex I L e)^m=reindex I L (e^m) :=
  (map_pow (reindexHom I L) e m).symm

theorem graph_even_power (m : ℕ) (hm : Even m) :
    (inverseTranspose (I:=I) (K:=L))^m=1 := by
  obtain ⟨k,rfl⟩ := hm
  rw [← two_mul,pow_mul,MatrixPrimeFrobeniusR6.graph_square,one_pow]

theorem graph_odd_power (m : ℕ) (hm : Odd m) :
    (inverseTranspose (I:=I) (K:=L))^m=inverseTranspose := by
  obtain ⟨k,rfl⟩ := hm
  rw [pow_succ,pow_mul,MatrixPrimeFrobeniusR6.graph_square,one_pow,one_mul]

theorem optionalGraph_power (b : Bool) (m : ℕ) :
    (optionalGraph I L b)^m=optionalGraph I L (powerGraph b m) := by
  cases b
  · rw [powerGraph_false]
    exact one_pow m
  · rcases Nat.even_or_odd m with hm|hm
    · rw [powerGraph_even true m hm]
      exact graph_even_power I L m hm
    · rw [powerGraph_odd true m hm]
      exact graph_odd_power I L m hm

theorem ambient_power (e : Equiv.Perm I) (b : Bool) (f : L ≃+* L) (m : ℕ) :
    (ambient I L e b f)^m=ambient I L (e^m) (powerGraph b m) (f^m) := by
  have hrg : Commute (reindex I L e) (optionalGraph I L b) := by
    cases b
    · exact Commute.one_right _
    · exact reindex_graph_commute I L e
  have hgc : Commute (optionalGraph I L b) (coefficients (I:=I) f) := by
    cases b
    · exact Commute.one_left _
    · exact graph_coefficients_commute I L f
  rw [ambient, ((reindex_coefficients_commute I L e f).mul_left hgc).mul_pow,
    hrg.mul_pow,reindex_power,optionalGraph_power,coefficients_power]
  rfl

theorem action_power (w : I → ℤ) (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (b : Bool) (f : L ≃+* L) (m : ℕ) :
    (action I L w e he b f)^m=
      action I L w (e^m) (WeightFiberCycleR6.power_preserves I w e he m)
        (powerGraph b m) (f^m) := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  rw [action_pow_val,action_val,ambient_power]

theorem action_power_false (w : I → ℤ) (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (f : L ≃+* L) (m : ℕ) :
    (action I L w e he false f)^m=
      action I L w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) false (f^m) := by
  rw [action_power,powerGraph_false]

theorem action_power_even (w : I → ℤ) (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (b : Bool) (f : L ≃+* L) (m : ℕ) (hm : Even m) :
    (action I L w e he b f)^m=
      action I L w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) false (f^m) := by
  rw [action_power,powerGraph_even b m hm]

theorem action_power_odd (w : I → ℤ) (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (b : Bool) (f : L ≃+* L) (m : ℕ) (hm : Odd m) :
    (action I L w e he b f)^m=
      action I L w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) b (f^m) := by
  rw [action_power,powerGraph_odd b m hm]

end Feit.WeightCentralizerActionPowersR7
