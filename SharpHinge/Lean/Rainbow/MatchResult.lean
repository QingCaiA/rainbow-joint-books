import Rainbow.MatchFinish
import Rainbow.FiveCheck

/-! Scaling and the Arm transfer adapt the earlier A3 interfaces. -/
namespace Rainbow.Hinge.Match
open Finset Filter Canopy
private lemma convert_five_fourths {k t D : ℕ} (hd : 1 ≤ D) (hi : k ≤ D*t^4) :
    Canopy.rate k ≤ ↑(D^2:ℕ)*((t^5:ℕ):ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [Canopy.fourth]
  exact_mod_cast show k^5 ≤ (D^2*t^5)^4 from calc
    _ ≤ (D*t^4)^5 := Nat.pow_le_pow_left hi _
    _ = D^5*t^20 := by ring
    _ ≤ D^8*t^20 := Nat.mul_le_mul_right _ (pow_le_pow_right₀ hd (by decide))
    _ = _ := by ring

set_option maxHeartbeats 600000 in
lemma integralFour (R k : ℕ) (hr : 2 ≤ R) (hk : R*(2*(2^4*R))^4 ≤ k) :
    ∃ t : ℕ, R ≤ t ∧ R*t^4 ≤ k ∧ 2*k ≤ t^5 ∧
      Canopy.rate k ≤ ↑((2^4*R)^2:ℕ)*((t^5:ℕ):ℝ) := by
  have ex : ∃ u : ℕ, k < R*(u+1)^4 := by
    refine ⟨k,?_⟩
    exact (Nat.lt_succ_self _).trans_le
      ((show k+1 ≤ (k+1)^4 by simpa using pow_le_pow_right₀ (by omega : 1 ≤ k+1) (by decide : 1 ≤ 4)).trans (Nat.le_mul_of_pos_left _ (by omega)))
  let t := Nat.find ex
  have h : k < R*(t+1)^4 := Nat.find_spec ex
  have lt : 2*(2^4*R) ≤ t := by
    by_contra! a
    exact not_le_of_gt h ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : t+1 ≤ 2*(2^4*R)) 4)).trans hk)
  have pos : 1 ≤ t := by omega
  have lo : R*t^4 ≤ k := by
    have e : ¬ k < R*(t-1+1)^4 := Nat.find_min ex (show t-1 < t by omega)
    rw [Nat.sub_add_cancel pos] at e
    exact not_lt.mp e
  have hi : k ≤ (2^4*R)*t^4 := by
    apply h.le.trans
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show t+1 ≤ 2*t by omega) 4)).trans_eq
      (by ring)
  refine ⟨t,by omega,lo,?_,?_⟩
  · linarith only [hi,Nat.mul_le_mul_right (t^4) lt]
  exact convert_five_fourths (by omega) hi


set_option maxHeartbeats 1000000 in
theorem forceFive (d : ℕ) (hd : 3 ≤ d) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    ∃ n : ℕ, Canopy.rate k ≤ (L:ℝ)*n ∧ ∃ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c → ∃ x y z u, Seed c d x y z u := by
  let q := threshold d
  let R := 4000*q
  have pq : 1 ≤ q := by unfold q threshold;omega
  have pr : 2 ≤ R := by unfold R;omega
  refine ⟨(2^4*R)^2,Nat.pow_pos (Nat.mul_pos (by decide) (by omega)),?_⟩
  filter_upwards [eventually_ge_atTop (R*(2*(2^4*R))^4),eventually_ge_atTop 1] with k hk pk
  obtain ⟨t,rt,lo,hi,rel⟩ := integralFour R k pr hk
  have pt : 1 ≤ t := by omega
  have z := Nat.mul_le_mul_right (t^4) pr
  have p : 1 ≤ t^4 := one_le_pow₀ pt
  obtain ⟨w,B,D,ws,a,small,tiny,bt,dt⟩ := ChainRate.distribute_two k (t^5) (t^3)
    (t^4) (pow_le_pow_right₀ pt (by decide)) pk hi (by omega)
  have cap : (t^5)^2/k+1 ≤ t^6 := by
    have g : (t^5)^2/k < t^6 := by
      rw [Nat.div_lt_iff_lt_mul pk]
      linarith only [Nat.mul_le_mul_left (t^6) (z.trans lo), (show 0 < t^10 by positivity)]
    omega
  refine ⟨_,rel,w,ws,any_budget pk w ws,?_⟩
  rintro c ⟨sc,match'⟩
  have mx (i) := (match' i).le.trans (Nat.mul_le_mul_left _ ((a i).trans cap))
  have H : Caps c univ B (t^4) (t^6) :=
    ⟨sc,p,by rw [← pow_mul]; exact pow_le_pow_right₀ pt (by decide),mx,
      fun i h => (match' i).le.trans (Nat.mul_le_mul_left _ (small i h))⟩
  have K : Caps c univ D (t^3) (t^6) :=
    ⟨sc,one_le_pow₀ pt,by rw [← pow_mul],mx,
      fun i h => (match' i).le.trans (Nat.mul_le_mul_left _ (tiny i h))⟩
  have eq (U : Finset (Fin k)) : mass c univ U = 2 * ∑ i ∈ U, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl (fun i _ => match' i)
  unfold R at lo rt
  have lt : q*t^4 < k/4 := by
    rw [mul_assoc] at lo
    have := Nat.mul_le_mul_right (t^4) pq
    omega
  apply finite hd (by omega : 4 ≤ t) (by simp) H K
  · rw [eq]
    change q*t^8 < _
    linarith only [bt,Nat.mul_lt_mul_of_pos_right lt p,Nat.zero_le ((k/4)*t^4)]
  rw [eq,dt]
  change q*t^7 < _
  linarith only [Nat.mul_lt_mul_of_pos_right lt (show 0 < t^3 by positivity),
    Nat.zero_le ((k/4)*t^3)]

open Finset Filter Graph Defect Cone Overlap

variable {W : Type*} [DecidableEq W] {G : W → W → Prop}
  {A B : Finset W} {j : W}

theorem armFive (sym : ∀ u v, G u v → G v u) (loop : ∀ u, ¬ G u u)
    (inter : A ∩ B = {j}) (sep : ∀ u ∈ A.erase j, ∀ v ∈ B.erase j, ¬ G u v)
    (ha : 3 ≤ A.card) (p : Arm G A B j) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      ∃ n : ℕ, (k:ℝ)^((5:ℝ)/4) ≤ (L:ℝ)*n ∧ ∃ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches w c → Graph.Copy c (A ∪ B) G := by
  let d := (A ∪ B).card^2+3
  obtain ⟨L,pos,h⟩ := forceFive d (by unfold d;omega)
  refine ⟨L,pos,?_⟩
  filter_upwards [h] with k hk
  obtain ⟨n,lo,w,ws,ex,all⟩ := hk
  refine ⟨n,lo,w,ws,ex,?_⟩
  intro c sc
  obtain ⟨_,_,_,_,seed⟩ := all c sc
  exact arm_copy sc.1 sym loop inter sep ha p seed (by unfold d;omega) (by unfold d;omega)

open Overlap.Example (V X)
open Nine (C)

theorem forceC :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      ∃ n : ℕ, (k:ℝ)^((5:ℝ)/4) ≤ (L:ℝ)*n ∧ ∃ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches w c → Graph.Copy c X C := by
  obtain ⟨inter,sa,_,_⟩ := Example.parts
  obtain ⟨_,_,_,ca,cb,sep⟩ := Variants.data true
  have l := centre_leaves (Variants.sym true) (Variants.loop true) Variants.slots
    (A:=Example.A) subset_union_left ((ca 6).mpr rfl)
  have r := centre_leaves (Variants.sym true) (Variants.loop true) Variants.slots
    (A:=Example.B) subset_union_right ((cb 8).mpr (.inl rfl))
  have ok : Arm C Example.A Example.B 8 :=
    ⟨6,7,(ca 6).mpr rfl,by decide,l,(cb 8).mpr (.inl rfl),
      (cb 7).mpr (.inr ⟨rfl,rfl⟩),by decide,r,.inr (by decide)⟩
  exact armFive (Variants.sym true) (Variants.loop true) inter sep (by omega) ok

theorem sharpC :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal X C k n} N ∧
        (k:ℝ)^((5:ℝ)/4) < (L:ℝ)*N ∧ (N:ℝ) ≤ 1281*(k:ℝ)^((5:ℝ)/4) := by
  obtain ⟨L,pos,h⟩ := forceC
  refine ⟨L,pos,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k hk pk
  obtain ⟨N,least,le⟩ := Five.leastC pk
  obtain ⟨n,lo,w,ws,_,all⟩ := hk
  have big : n < N := by
    by_contra! low
    obtain ⟨c,s,m,no⟩ := least.1 n low w ws
    exact no (all c ⟨s,m⟩)
  exact ⟨N,least,lo.trans_lt (mul_lt_mul_of_pos_left (by exact_mod_cast big) (by positivity)),le⟩

end Rainbow.Hinge.Match
