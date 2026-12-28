import Rainbow.FiveHost

namespace Rainbow.Five
open Filter Finset Hinge Overlap
open Overlap.Example (V X)
open Nine (C)

theorem parameters {k n : ℕ} (hk : 1 ≤ k) (hn : 1280*(k:ℝ)^((5:ℝ)/4) ≤ n) :
    ∃ r : ℕ, 1 ≤ r ∧ k ≤ r^4 ∧ 40*r^5 ≤ n := by
  have ex : ∃ r : ℕ, k ≤ r^4 :=
    ⟨k,by simpa using pow_le_pow_right₀ hk (by decide : 1 ≤ 4)⟩
  let r := Nat.find ex
  have lo : k ≤ r^4 := Nat.find_spec ex
  have pr : 1 ≤ r := by
    by_contra! h
    rw [show r=0 by omega] at lo
    norm_num at lo
    omega
  have hi : r^4 ≤ 16*k := by
    by_cases o : r=1
    · rw [o,one_pow];omega
    have prev : (r-1)^4 < k := lt_of_not_ge (Nat.find_min ex (show r-1<r by omega))
    have z := Nat.pow_le_pow_left (show r ≤ 2*(r-1) by omega) 4
    rw [mul_pow] at z
    omega
  refine ⟨r,pr,lo,?_⟩
  have lim : (r:ℝ)^5 ≤ 32*Canopy.rate k := by
    have rt : 0 ≤ Canopy.rate k := Real.rpow_nonneg (by positivity) _
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,Canopy.fourth]
    exact_mod_cast show (r^5)^4 ≤ 32^4*k^5 from calc
      _ = (r^4)^5 := by ring
      _ ≤ (16*k)^5 := Nat.pow_le_pow_left hi _
      _ = _ := by ring
  change 1280*Canopy.rate k ≤ n at hn
  exact_mod_cast (show 40*(r:ℝ)^5 ≤ n by linarith only [hn,lim])

theorem realizeC {k n : ℕ} (hk : 1 ≤ k) (hn : 1280*(k:ℝ)^((5:ℝ)/4) ≤ n)
    (w : Fin k → ℕ) (hw : (∑ i,w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ ¬ Graph.Copy c X C := by
  obtain ⟨r,pr,lo,big⟩ := parameters hk hn
  exact discrete hk lo pr big w hw

theorem leastC {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, IsLeast {n | Graph.Universal X C k n} N ∧
      (N:ℝ) ≤ 1281*(k:ℝ)^((5:ℝ)/4) := by
  let r := (k:ℝ)^((5:ℝ)/4)
  have one : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  have good : Graph.Universal X C k ⌈1280*r⌉₊ := by
    intro n hn w hw
    obtain ⟨c,m,h⟩ := realizeC hk ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) w hw
    exact ⟨c,m.1,m.2,h⟩
  classical
  have ex : ∃ n, Graph.Universal X C k n := ⟨_,good⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  have le : (Nat.find ex:ℝ) ≤ ↑⌈1280*r⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex good)
  change _ ≤ 1281*r
  linarith only [one,le,Nat.ceil_lt_add_one (show 0 ≤ 1280*r by linarith)]

theorem boundsC :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal X C k n} N ∧
        (k:ℝ)^((6:ℝ)/5) < (L:ℝ)*N ∧ (N:ℝ) ≤ 1281*(k:ℝ)^((5:ℝ)/4) := by
  obtain ⟨L,pos,h⟩ := A3.forceC
  refine ⟨L,pos,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k hk pk
  obtain ⟨N,least,le⟩ := leastC pk
  obtain ⟨n,lo,w,ws,_,all⟩ := hk
  have big : n < N := by
    by_contra! low
    obtain ⟨c,s,m,no⟩ := least.1 n low w ws
    exact no (all c ⟨s,m⟩)
  exact ⟨N,least,lo.trans_lt (mul_lt_mul_of_pos_left (by exact_mod_cast big) (by positivity)),le⟩

end Rainbow.Five
