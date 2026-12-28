import Rainbow.A3Bill
import Rainbow.A3Nine

/-! Integer conversion for the six-fifths exponent. -/
open Finset
namespace Rainbow.Hinge.A3
open Book Canopy Defect
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z : Finset V} {c : V → V → C} {B D : Finset C} {x y z w : V}
  {b A q m d h a t r s : ℕ}

open Filter

noncomputable def sixthScale (k : ℕ) : ℝ := (k : ℝ) ^ ((6:ℝ)/5)

theorem sixthScale_pow (k : ℕ) : sixthScale k ^ 5 = (k : ℝ)^6 := by
  unfold sixthScale
  rw [← Real.rpow_mul_natCast (by positivity)]
  rw [show (6:ℝ)/5 * (↑(5:ℕ):ℝ) = (↑(6:ℕ):ℝ) by norm_num,Real.rpow_natCast]

private lemma convert_six_fifths {k t D : ℕ} (hd : 1 ≤ D) (hi : k ≤ D*t^5) :
    sixthScale k ≤ ↑(D^2:ℕ)*((t^6:ℕ):ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
  rw [sixthScale_pow]
  exact_mod_cast show k^6 ≤ (D^2*t^6)^5 from calc
    _ ≤ (D*t^5)^6 := Nat.pow_le_pow_left hi _
    _ = D^6*t^30 := by ring
    _ ≤ D^10*t^30 := Nat.mul_le_mul_right _ (pow_le_pow_right₀ hd (by decide))
    _ = _ := by ring

set_option maxHeartbeats 600000 in
lemma integralFive (R k : ℕ) (hr : 2 ≤ R) (hk : R*(2*(2^5*R))^5 ≤ k) :
    ∃ t : ℕ, R ≤ t ∧ R*t^5 ≤ k ∧ 2*k ≤ t^6 ∧
      sixthScale k ≤ ↑((2^5*R)^2:ℕ)*((t^6:ℕ):ℝ) := by
  have ex : ∃ u : ℕ, k < R*(u+1)^5 := by
    refine ⟨k,?_⟩
    exact (Nat.lt_succ_self _).trans_le
      ((show k+1 ≤ (k+1)^5 by simpa using pow_le_pow_right₀ (by omega : 1 ≤ k+1) (by decide : 1 ≤ 5)).trans (Nat.le_mul_of_pos_left _ (by omega)))
  let t := Nat.find ex
  have h : k < R*(t+1)^5 := Nat.find_spec ex
  have lt : 2*(2^5*R) ≤ t := by
    by_contra! a
    exact not_le_of_gt h ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : t+1 ≤ 2*(2^5*R)) 5)).trans hk)
  have pos : 1 ≤ t := by omega
  have lo : R*t^5 ≤ k := by
    have e : ¬ k < R*(t-1+1)^5 := Nat.find_min ex (show t-1 < t by omega)
    rw [Nat.sub_add_cancel pos] at e
    exact not_lt.mp e
  have hi : k ≤ (2^5*R)*t^5 := by
    apply h.le.trans
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show t+1 ≤ 2*t by omega) 5)).trans_eq
      (by ring)
  refine ⟨t,by omega,lo,?_,?_⟩
  · linarith only [hi,Nat.mul_le_mul_right (t^5) lt]
  exact convert_six_fifths (by omega) hi


theorem makeBand (pt : 1 ≤ t)
    (large : 2*mult d*t^4 < (rows c S B d (4*t^4) z).card) :
    ∃ W h, Band c S B d (t^4) (4*t^4) h z W := by
  let W := rows c S B d (4*t^4) z
  let l := 32*(d+1)
  let h := W.card/l
  have eq : mult d = 2*l := by unfold mult l;ring
  have pl : 0 < l := by unfold l; positivity
  have size : 4*t^4 ≤ h := by
    apply (Nat.le_div_iff_mul_le pl).mpr
    change 2*mult d*t^4 < W.card at large
    rw [eq] at large
    linarith only [large]
  have ph : 1 ≤ h := (one_le_pow₀ (n:=4) pt).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans size)
  refine ⟨W,h,rfl,Nat.le_mul_of_pos_left _ (by decide),size,one_le_pow₀ pt,?_,?_⟩
  · exact Nat.mul_div_le W.card l
  have f : W.card < (h+1)*l := (Nat.div_lt_iff_lt_mul pl).mp (Nat.lt_succ_self h)
  rw [eq]
  linarith only [f,Nat.mul_le_mul_right l ph]

set_option maxHeartbeats 1200000 in
theorem finiteSix (hd : 3 ≤ d)
    (hq : errorFactor d + mult d + feeConst d + 2 ≤ q)
    (pt : 1 ≤ t) (size : S.card = t^6) (H : Caps c S B (t^5) (t^7))
    (K : Caps c S D (t^4) (t^7))
    (big : 800*q*t^10 < mass c S B) (tiny : 800*q*t^9 < mass c S D) :
    ∃ x y z w, Seed c d x y z w := by
  by_contra bad
  have no : Absent c d := bad
  let W := rows c S B d (4*t^4)
  let Z := sel S (fun z => 2*mult d*t^4 < (W z).card)
  have sz : Z ⊆ S := fun _ e => (mem_sel.mp e).1
  have many : 4*t^4 < Z.card := by
    by_contra! few
    have step (z) (hz : z ∈ S) : (W z).card ≤ 2*mult d*t^4 + if z ∈ Z then S.card else 0 := by
      split_ifs with l
      · exact (card_le_card (show W z ⊆ S from fun _ e => (mem_sel.mp e).1)).trans
          (Nat.le_add_left ..)
      rw [add_zero]
      exact le_of_not_gt (fun r => l (mem_sel.mpr ⟨hz,r⟩))
    have e := sum_le_sum step
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sz,
      sum_const,sum_const,smul_eq_mul,smul_eq_mul,size] at e
    have hs : 8*t^7 ≤ 4*t^4*(4*t^4) := by
      linarith only [show t^7 ≤ t^8 from pow_le_pow_right₀ pt (by decide),Nat.zero_le (t^8)]
    have hm : S.card*(2*t^5) ≤ t^4*(4*t^4)*(4*t^4) := by
      rw [size]
      linarith only [show t^11 ≤ t^12 from pow_le_pow_right₀ pt (by decide),Nat.zero_le (t^12)]
    have pm : 1 ≤ 4*t^4 := by change 0 < 4*t^4; positivity
    have bd := sharpCoverage H no hd hs pm hm
    rw [size] at bd
    unfold W at e
    have f : factor (d+1) ≤ q := by unfold errorFactor at hq;omega
    linarith only [big,e,bd,Nat.mul_le_mul_right (t^6) few,
      Nat.mul_le_mul_right (t^10) f,Nat.mul_le_mul_right (t^10) (show errorFactor d ≤ q by omega),
      Nat.mul_le_mul_right (t^10) (show mult d ≤ q by omega),
      Nat.mul_le_mul_right (t^10) (show 1 ≤ q by omega),Nat.zero_le (q*t^10)]
  have small := twoBills H K no hd pt size sz many (fun _ p => makeBand pt (mem_sel.mp p).2)
  linarith only [tiny,small,Nat.mul_le_mul_right (t^9) (show feeConst d ≤ q by omega),
    Nat.zero_le (q*t^9)]

set_option maxHeartbeats 1000000 in
theorem forceSix (d : ℕ) (hd : 3 ≤ d) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    ∃ n : ℕ, sixthScale k ≤ (L:ℝ)*n ∧ ∃ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c → ∃ x y z u, Seed c d x y z u := by
  obtain ⟨q,hq⟩ : ∃ q, errorFactor d + mult d + feeConst d + 2 ≤ q := ⟨_,le_rfl⟩
  let R := 4000*q
  have pq : 1 ≤ q := by omega
  have pr : 2 ≤ R := by unfold R;omega
  refine ⟨(2^5*R)^2,Nat.pow_pos (Nat.mul_pos (by decide) (by omega)),?_⟩
  filter_upwards [eventually_ge_atTop (R*(2*(2^5*R))^5),eventually_ge_atTop 1] with k hk pk
  obtain ⟨t,rt,lo,hi,rel⟩ := integralFive R k pr hk
  have pt : 1 ≤ t := by omega
  have z := Nat.mul_le_mul_right (t^5) pr
  have p : 1 ≤ t^5 := one_le_pow₀ pt
  obtain ⟨w,B,D,ws,a,small,tiny,bt,dt⟩ := ChainRate.distribute_two k (t^6) (t^4)
    (t^5) (pow_le_pow_right₀ pt (by decide)) pk hi (by omega)
  have cap : (t^6)^2/k+1 ≤ t^7 := by
    have g : (t^6)^2/k < t^7 := by
      rw [Nat.div_lt_iff_lt_mul pk]
      linarith only [Nat.mul_le_mul_left (t^7) (z.trans lo), (show 0 < t^12 by positivity)]
    omega
  refine ⟨_,rel,w,ws,any_budget pk w ws,?_⟩
  rintro c ⟨sc,match'⟩
  have mx (i) := (match' i).le.trans (Nat.mul_le_mul_left _ ((a i).trans cap))
  have H : Caps c univ B (t^5) (t^7) :=
    ⟨sc,p,by rw [← pow_mul]; exact pow_le_pow_right₀ pt (by decide),mx,
      fun i h => (match' i).le.trans (Nat.mul_le_mul_left _ (small i h))⟩
  have K : Caps c univ D (t^4) (t^7) :=
    ⟨sc,one_le_pow₀ pt,by rw [← pow_mul]; exact pow_le_pow_right₀ pt (by decide),mx,
      fun i h => (match' i).le.trans (Nat.mul_le_mul_left _ (tiny i h))⟩
  have eq (U : Finset (Fin k)) : mass c univ U = 2 * ∑ i ∈ U, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl (fun i _ => match' i)
  unfold R at lo rt
  have lt : 800*q*t^5 < k/4 := by
    rw [mul_assoc] at lo ⊢
    have := Nat.mul_le_mul_right (t^5) pq
    omega
  apply finiteSix hd (q:=q) hq pt (by simp) H K
  · rw [eq]
    linarith only [bt,Nat.mul_lt_mul_of_pos_right lt p,Nat.zero_le ((k/4)*t^5)]
  rw [eq,dt]
  linarith only [Nat.mul_lt_mul_of_pos_right lt (show 0 < t^4 by positivity),
    Nat.zero_le ((k/4)*t^4)]

end Rainbow.Hinge.A3
