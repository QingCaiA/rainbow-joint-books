import Rainbow.Brackets
import Rainbow.A3Force

/-! The same seed theorem applies to all the original Arm gluings.
The final statement uses exactly the original nine-vertex graph. -/
namespace Rainbow.Hinge.A3
open Finset Filter Graph Defect Cone Overlap

variable {W : Type*} [DecidableEq W] {G : W → W → Prop}
  {A B : Finset W} {j : W}

theorem armForce (sym : ∀ u v, G u v → G v u) (loop : ∀ u, ¬ G u u)
    (inter : A ∩ B = {j}) (sep : ∀ u ∈ A.erase j, ∀ v ∈ B.erase j, ¬ G u v)
    (ha : 3 ≤ A.card) (p : Arm G A B j) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      ∃ n : ℕ, hingeRate k ≤ (L:ℝ)*n ∧ ∃ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches w c → Graph.Copy c (A ∪ B) G := by
  let d := (A ∪ B).card^2+3
  obtain ⟨L,pos,h⟩ := forceSeven d (by unfold d;omega)
  refine ⟨L,pos,?_⟩
  filter_upwards [h] with k hk
  obtain ⟨n,lo,w,ws,ex,all⟩ := hk
  refine ⟨n,lo,w,ws,ex,?_⟩
  intro c sc
  obtain ⟨_,_,_,_,seed⟩ := all c sc
  exact arm_copy sc.1 sym loop inter sep ha p seed (by unfold d;omega) (by unfold d;omega)

open Overlap.Example (V X)
open Nine (C)

noncomputable def edgesC : Finset (V × V) :=
  {(0,1),(1,2),(2,8),(0,6),(1,6),(2,6),(6,8),(7,8),
    (3,7),(3,8),(4,7),(4,8),(5,7),(5,8)}

set_option maxHeartbeats 1000000 in
theorem original :
    X = (univ : Finset V) ∧ edgesC.card = 14 ∧
      (∀ i j, C i j ↔ (i,j) ∈ edgesC ∨ (j,i) ∈ edgesC) ∧
      C 1 2 ∧ ¬ C 1 8 := by decide

theorem nineForce :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      ∃ n : ℕ, hingeRate k ≤ (L:ℝ)*n ∧ ∃ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 ∧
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
  exact armForce (Variants.sym true) (Variants.loop true) inter sep (by omega) ok

theorem nineBounds :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal X C k n} N ∧
        (k:ℝ)^((7:ℝ)/6) < (L:ℝ)*N ∧ (N:ℝ) ≤ 12289*(k:ℝ)^((4:ℝ)/3) := by
  obtain ⟨L,pos,h⟩ := nineForce
  obtain ⟨_,_,up⟩ := Nine.bounds
  refine ⟨L,pos,?_⟩
  filter_upwards [h,up] with k hk hu
  obtain ⟨N,least,_,bound⟩ := hu
  obtain ⟨n,lo,w,ws,_,all⟩ := hk
  have big : n < N := by
    by_contra! low
    obtain ⟨c,s,m,no⟩ := least.1 n low w ws
    exact no (all c ⟨s,m⟩)
  exact ⟨N,least,lo.trans_lt (mul_lt_mul_of_pos_left (by exact_mod_cast big) (by positivity)),bound⟩

end Rainbow.Hinge.A3
