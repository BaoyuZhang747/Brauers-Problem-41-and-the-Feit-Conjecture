import Feit.TypeAVaryingTorusReturnR10

/-! Integer telescoping for an ordered cyclic torus. The internal signed
scale q and final signed scale t are distinct. The common scalar remains
ONE weighted sum of the supplied constants; no blockwise scalar or new
numerator witness is introduced. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeAOrderedExponentTelescopeR10

theorem prefix_relation (q h : ℤ) (a b c : ℕ→ℤ) (r : ℕ) :
    (∀j,j<r→q*a (j+1)-a j=h*b j+c j) →
    q^r*a r-a 0 =
      h*(∑j∈Finset.range r,q^j*b j)+(∑j∈Finset.range r,q^j*c j) := by
  induction r with
  | zero =>
    intro _
    simp
  | succ r ih =>
    intro hs
    have hi := ih (fun j hj=>hs j (Nat.lt_trans hj (Nat.lt_succ_self r)))
    have hj := hs r (Nat.lt_succ_self r)
    calc
      q^(r+1)*a (r+1)-a 0 =
          (q^r*a r-a 0)+q^r*(q*a (r+1)-a r) := by rw [pow_succ]; ring
      _ = h*(∑j∈Finset.range (r+1),q^j*b j)+
          (∑j∈Finset.range (r+1),q^j*c j) := by
        rw [hi,hj]
        simp only [Finset.sum_range_succ]
        ring

theorem terminal (q t h : ℤ) (a b c : ℕ→ℤ) (r : ℕ)
    (hs : ∀j,j<r→q*a (j+1)-a j=h*b j+c j)
    (ht : t*a (r+1)-a r=h*b r+c r) :
    (q^r*t)*a (r+1)-a 0 =
      h*(∑j∈Finset.range (r+1),q^j*b j)+
        (∑j∈Finset.range (r+1),q^j*c j) := by
  calc
    (q^r*t)*a (r+1)-a 0 =
        (q^r*a r-a 0)+q^r*(t*a (r+1)-a r) := by ring
    _ = h*(∑j∈Finset.range (r+1),q^j*b j)+
        (∑j∈Finset.range (r+1),q^j*c j) := by
      rw [prefix_relation q h a b c r hs,ht]
      simp only [Finset.sum_range_succ]
      ring

end Feit.TypeAOrderedExponentTelescopeR10
