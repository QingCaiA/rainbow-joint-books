import Rainbow.CrossTier
import Rainbow.Quotas
import Rainbow.Simultaneous
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Integer conversion adapted from Defect.ForcePairs. -/
namespace Rainbow.Hinge
open Filter Finset Canopy

noncomputable def jointRate (k : ℕ) : ℝ := (k : ℝ) ^ ((16:ℝ)/15)

theorem jointRate_pow (k : ℕ) : jointRate k ^ 15 = (k : ℝ)^16 := by
  unfold jointRate
  rw [← Real.rpow_mul_natCast (by positivity)]
  rw [show (16:ℝ)/15 * (↑(15:ℕ):ℝ) = (↑(16:ℕ):ℝ) by norm_num,Real.rpow_natCast]

private lemma convert_bound {k t D : ℕ} (hd : 1 ≤ D) (hi : k ≤ D*t^15) :
    jointRate k ≤ ↑(D^2:ℕ)*((t^16:ℕ):ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (15:ℕ) ≠ 0) (by positivity)
  rw [jointRate_pow]
  exact_mod_cast show k^16 ≤ (D^2*t^16)^15 from calc
    _ ≤ (D*t^15)^16 := Nat.pow_le_pow_left hi _
    _ = D^16*t^240 := by ring
    _ ≤ D^30*t^240 := Nat.mul_le_mul_right _ (pow_le_pow_right₀ hd (by decide))
    _ = _ := by ring

set_option maxHeartbeats 600000 in
lemma integral (R k : ℕ) (hr : 2 ≤ R) (hk : R*(2*(2^15*R))^15 ≤ k) :
    ∃ t : ℕ, R ≤ t ∧ R*t^15 ≤ k ∧ 2*k ≤ t^16 ∧
      jointRate k ≤ ↑((2^15*R)^2:ℕ)*((t^16:ℕ):ℝ) := by
  have ex : ∃ u : ℕ, k < R*(u+1)^15 := by
    refine ⟨k,?_⟩
    exact (Nat.lt_succ_self _).trans_le
      ((show k+1 ≤ (k+1)^15 by simpa using pow_le_pow_right₀ (by omega : 1 ≤ k+1) (by decide : 1 ≤ 15)).trans (Nat.le_mul_of_pos_left _ (by omega)))
  let t := Nat.find ex
  have h : k < R*(t+1)^15 := Nat.find_spec ex
  have lt : 2*(2^15*R) ≤ t := by
    by_contra! a
    exact not_le_of_gt h ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : t+1 ≤ 2*(2^15*R)) 15)).trans hk)
  have pos : 1 ≤ t := by omega
  have lo : R*t^15 ≤ k := by
    have e : ¬ k < R*(t-1+1)^15 := Nat.find_min ex (show t-1 < t by omega)
    rw [Nat.sub_add_cancel pos] at e
    exact not_lt.mp e
  have hi : k ≤ (2^15*R)*t^15 := by
    apply h.le.trans
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show t+1 ≤ 2*t by omega) 15)).trans_eq
      (by ring)
  refine ⟨t,by omega,lo,?_,?_⟩
  · linarith only [hi,Nat.mul_le_mul_right (t^15) lt]
  exact convert_bound (by omega) hi

end Rainbow.Hinge
