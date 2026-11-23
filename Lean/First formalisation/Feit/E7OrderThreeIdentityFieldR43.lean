import Feit.E7IsolatedJordanTransportR36

/-! Current e7_order_three.tex A7: the identity-parameter field case consumes
ordinary covariance directly. Label fixedness is supplied by the retained
uniform-label theorem. No inverse field-parameter hypothesis or degree
injection is used. This is kept separate from the accepted rationality
module so its proof is reused unchanged. -/

noncomputable section
namespace Feit.E7OrderThreeIdentityFieldR43

theorem field_fixed
    {T D I : Type*} [Group T] [Group D]
    (s : D) (phi : MulAut T) (factorDegrees : I → ℕ × ℕ)
    (J : F4IsolatedJordanAdapterR34.JordanSource s phi 3 factorDegrees)
    (hparameter : J.fieldParameter = s) (hlabel : ∀ i, J.fieldLabel i = i) :
    ∀ i g, J.character s i (phi g) = J.character s i g := by
  intro i g
  have h := J.ordinary_covariance i (phi g)
  simpa only [hparameter, hlabel i, phi.symm_apply_apply] using h

end Feit.E7OrderThreeIdentityFieldR43
