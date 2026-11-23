import Feit.B3OriginalSplitGL3GeometryR49

/-! The original a=0 GU3 rational representative uses Int(r)F_q in both
odd residue classes. The same diagonal fourth root, inverse Weyl element,
central scalar and multiplier are retained. Standard embedding and entrywise
Frobenius laws are the precise geometric inputs; rationality, the swap and
the scalar lift are deductions. No GU3 classification or character outcome
is assumed here. The actual same-class GU3 identification remains a separate
published source application. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3UnitaryOriginalGeometryR50
open scoped MatrixGroups
open SL2BruhatCoordinatesR19 E6CyclicSubgroupR38
open B3OriginalSplitGL3GeometryR49

theorem fourth_root_frobenius_one {K : Type*} [Field K]
    (i : Kˣ) (hi : i^2=-1) (q : ℕ) (hq : q%4=1) : i^q=i := by
  have hi4 : i^4=1 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,hi]
    simp
  have hq' : q=4*(q/4)+1 := by omega
  rw [hq',pow_add,pow_mul,hi4,one_pow,one_mul,pow_one]

variable {K D : Type*} [Field K] [Group D]
  (iota : Kˣ →* D) (hcentral : ∀ c g, Commute (iota c) g)
  (embedding : SL(2,K) →* D)
  (hminus : embedding (diagonalHom (-1))=iota (-1))
  (multiplier : D →* Kˣ)
  (hScalarMultiplier : ∀ c, multiplier (iota c)=c^2)
  (hSymplecticMultiplier : ∀ g, multiplier (embedding g)=1)
  (sigma : MulAut Kˣ) (F : MulAut D)
  (hScalarFrobenius : ∀ c, F (iota c)=iota (sigma c))
  (q : ℕ) (hq : q%4=1 ∨ q%4=3)
  (hUpperFrobenius : ∀ x : K, F (embedding (upper x))=embedding (upper (x^q)))
  (hLowerFrobenius : ∀ x : K, F (embedding (lower x))=embedding (lower (x^q)))
  (hDiagonalFrobenius : ∀ c, F (embedding (diagonalHom c))=embedding (diagonalHom (sigma c)))
  (i : Kˣ) (hi : i^2=-1) (hScalarPower : sigma i=i^q)

include hcentral hminus hScalarMultiplier hSymplecticMultiplier
  hScalarFrobenius hq hUpperFrobenius hLowerFrobenius hDiagonalFrobenius hi hScalarPower in
/-- The actual twisted Frobenius, rational swap, scalar lift and multiplier
for both original GU3 residues. The multiplier and square of the full
parameter are retained as separate conclusions. -/
theorem original_unitary_parameter_geometry
    (tau : Kˣ) (htau : sigma tau=(if q%4=1 then -1 else 1)*tau) :
    let delta : Kˣ := if q%4=1 then -1 else 1
    let y := embedding (diagonalHom i)
    let r := embedding ((weyl : SL(2,K))⁻¹)
    let Fu := MulAut.conj r * F
    let s := iota tau*y
    y^2=iota (-1) ∧
    Fu r=r ∧
    r*y*r⁻¹=iota (-1)*y ∧
    Fu y=iota delta*y ∧
    Fu s=s ∧
    multiplier s=tau^2 ∧
    s^2=iota (tau^2*(-1)) ∧
    r*s*r⁻¹=iota (-1)*s := by
  dsimp only
  let delta : Kˣ := if q%4=1 then -1 else 1
  let y := embedding (diagonalHom i)
  let r := embedding ((weyl : SL(2,K))⁻¹)
  let Fu : MulAut D := MulAut.conj r * F
  have hdelta : delta^2=1 := by
    dsimp only [delta]
    split <;> simp
  have hy2 : y^2=iota (-1) := by
    rw [show y=embedding (diagonalHom i) from rfl,←map_pow,←map_pow,hi,hminus]
  have hqOdd : Odd q := by
    rcases hq with hq | hq
    · exact ⟨2*(q/4),by omega⟩
    · exact ⟨2*(q/4)+1,by omega⟩
  have hneg : (-1:K)^q=-1 := hqOdd.neg_one_pow
  have hwF : F (embedding (weyl : SL(2,K)))=embedding weyl := by
    simp only [weyl_word,map_mul,hUpperFrobenius,hLowerFrobenius,hneg,one_pow]
  have hrF : F r=r := by
    change F (embedding ((weyl : SL(2,K))⁻¹))=embedding ((weyl : SL(2,K))⁻¹)
    simp only [map_inv,hwF]
  have hrFu : Fu r=r := by
    change r*F r*r⁻¹=r
    rw [hrF,mul_inv_cancel_right]
  have hry : r*y*r⁻¹=iota (-1)*y := by
    change embedding ((weyl : SL(2,K))⁻¹)*embedding (diagonalHom i)*
      (embedding ((weyl : SL(2,K))⁻¹))⁻¹=iota (-1)*embedding (diagonalHom i)
    rw [←map_inv,inv_inv,←map_mul,←map_mul,literal_weyl_inverse_diagonal,
      inverse_fourth_root i hi,map_mul,map_mul,hminus]
  have hscalar : ∀ c, Fu (iota c)=iota (sigma c) := by
    intro c
    change r*F (iota c)*r⁻¹=iota (sigma c)
    rw [hScalarFrobenius,←(hcentral (sigma c) r).eq,mul_inv_cancel_right]
  have hyFu : Fu y=iota delta*y := by
    rcases hq with hq | hq
    · have hyF : F y=y := by
        rw [show y=embedding (diagonalHom i) from rfl,hDiagonalFrobenius,
          hScalarPower,fourth_root_frobenius_one i hi q hq]
      change r*F y*r⁻¹=iota delta*y
      rw [hyF,hry]
      simp only [delta,hq,if_true]
    · have hyF : F y=iota (-1)*y := by
        rw [show y=embedding (diagonalHom i) from rfl,hDiagonalFrobenius,
          hScalarPower,fourth_root_frobenius i hi q hq,map_mul,map_mul,hminus]
      change r*F y*r⁻¹=iota delta*y
      calc
        r*F y*r⁻¹=iota (-1)*(r*y*r⁻¹) := by
          rw [hyF,←mul_assoc r (iota (-1)) y,←(hcentral (-1) r).eq]
          simp only [mul_assoc]
        _=iota delta*y := by
          rw [hry,←mul_assoc,←map_mul]
          simp [delta,hq]
  have hsF : Fu (iota tau*y)=iota tau*y := by
    have ht : sigma tau=delta*tau := htau
    rw [map_mul,hscalar,hyFu,←mul_assoc,←map_mul,ht]
    have hh : (delta*tau)*delta=tau := by
      rw [mul_right_comm,←pow_two,hdelta,one_mul]
    rw [hh]
  have hmult : multiplier (iota tau*y)=tau^2 := by
    rw [map_mul,hScalarMultiplier,show y=embedding (diagonalHom i) from rfl,
      hSymplecticMultiplier,mul_one]
  have hs2 : (iota tau*y)^2=iota (tau^2*(-1)) := by
    rw [(hcentral tau y).mul_pow,←map_pow,hy2,←map_mul]
  have hrs : r*(iota tau*y)*r⁻¹=iota (-1)*(iota tau*y) := by
    calc
      r*(iota tau*y)*r⁻¹=iota tau*(r*y*r⁻¹) := by
        rw [←mul_assoc r (iota tau) y,←(hcentral tau r).eq]
        simp only [mul_assoc]
      _=iota tau*(iota (-1)*y) := by rw [hry]
      _=iota (-1)*(iota tau*y) := by
        rw [←mul_assoc,(hcentral tau (iota (-1))).eq,mul_assoc]
  exact ⟨hy2,hrFu,hry,hyFu,hsF,hmult,hs2,hrs⟩

set_option pp.maxSteps 20000 in
#check fourth_root_frobenius_one
set_option pp.maxSteps 20000 in
#check original_unitary_parameter_geometry
end Feit.B3UnitaryOriginalGeometryR50
