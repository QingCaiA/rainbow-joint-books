import Rainbow.Pivot

open Finset
namespace Rainbow.Hinge
open Book Canopy Defect
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y : Finset V} {c : V → V → C} {B D : Finset C} {x y z w : V}
  {b A q m d h a : ℕ}

def SplitView (c : V → V → C) (S : Finset V) (m : ℕ) (x z y : V) :=
  Light c S m x y ∧ Light c S m z y ∧ c x y ≠ c z y

lemma reduceDeep {i j : ℕ} (le : i ≤ j) (p : Deep c d x j y) : Deep c d x i y := by
  induction j,le using Nat.le_induction with
  | base => exact p
  | succ _ _ ih => exact ih (descend p)

lemma common (sub : Y ⊆ S) (large : 2*d*m < Y.card)
    (v : ∀ y ∈ Y, SplitView c S m x z y) (F : Finset C) (small : F.card ≤ d) :
    ∃ y ∈ Y, c x y ∉ F ∧ c z y ∉ F := by
  by_contra! no
  have a := banned Y x F (light_cap sub (fun y hy => (v y hy).1))
  have b' := banned Y z F (light_cap sub (fun y hy => (v y hy).2.1))
  have t := split_count (U:=Y) (fun y => c x y ∈ F) (fun y => c z y ∈ F)
    (fun y hy => or_iff_not_imp_left.mpr (no y hy))
  linarith only [a,b',t,large,Nat.mul_le_mul_right m small]

theorem promote (sub : Y ⊆ S) (large : 2*d*m < Y.card)
    (v : ∀ y ∈ Y, SplitView c S m x z y)
    (deep : ∀ y ∈ Y, Deep c d x (d+1) y) : Deep c d x (d+1) z := by
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.zero_lt_of_lt large)
  refine ⟨fun e => (v _ hy).2.2 (by rw [e]),fun F hf => ?_⟩
  obtain ⟨u,hu,a,b'⟩ := common sub large v F hf
  exact ⟨u,descend (deep _ hu),(v _ hu).2.1.1,(v _ hu).2.2,a,b'⟩

lemma reverseView (v : SplitView c S m x z y) : SplitView c S m z x y :=
  ⟨v.2.1,v.1,v.2.2.symm⟩

theorem shared (sub : Y ⊆ S) (large : 2*d*m < Y.card)
    (v : ∀ y ∈ Y, SplitView c S m x z y) : Deep c d x 1 z := by
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.zero_lt_of_lt large)
  refine ⟨fun e => (v _ hy).2.2 (by rw [e]),fun F hf => ?_⟩
  obtain ⟨u,hu,a,b'⟩ := common sub large v F hf
  exact ⟨u,(v _ hu).1.1,(v _ hu).2.1.1,(v _ hu).2.2,a,b'⟩

def Rejected (c : V → V → C) (d : ℕ) (x y : V) : Prop :=
  ¬ Hot c d y ∨ (¬ Hot c d x ∧ ¬ Deep c d x (d+1) y)

theorem weak_pair (H : Caps c S B b A) (hs : A ≤ m*m) (pos : 1 ≤ m) (x z : V) :
    count S (fun y => Rejected c d x y ∧ SplitView c S m x z y)
      ≤ (factor (d+1) + 2*d)*m := by
  let R (x y : V) := ¬ Deep c d x (d+1) y
  obtain ⟨P⟩ := localObstruction (c:=c) (d:=d) R (fun _ _ p => p)
  let Y := sel S (fun y => Rejected c d x y ∧ SplitView c S m x z y)
  let T := sel Y (R z)
  have sy : Y ⊆ S := fun _ e => (mem_sel.mp e).1
  have weak : T.card ≤ factor (d+1)*m := by
    apply localViews (x:=x) (z:=z) H P Subset.rfl (fun _ e => sy (mem_sel.mp e).1) hs pos
    · intro y hy
      obtain ⟨u,p⟩ := mem_sel.mp hy
      exact ⟨fun f => (mem_sel.mp u).2.1.elim (fun no => no ⟨x,f⟩) (fun h => h.2 f),p⟩
    exact fun _ hy => (mem_sel.mp (mem_sel.mp hy).1).2.2
  have st : T ⊆ Y := fun _ e => (mem_sel.mp e).1
  have rem : (Y \ T).card ≤ 2*d*m := by
    by_contra! big
    have ok (y) (hy : y ∈ Y \ T) : Deep c d z (d+1) y :=
      of_not_not fun no => (mem_sdiff.mp hy).2 (mem_sel.mpr ⟨(mem_sdiff.mp hy).1,no⟩)
    have g := promote (x:=z) (z:=x) (sdiff_subset.trans sy) big
      (fun y hy => reverseView (mem_sel.mp (mem_sdiff.mp hy).1).2.2) ok
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.zero_lt_of_lt big)
    exact (mem_sel.mp (mem_sdiff.mp hy).1).2.1.elim
      (fun no => no ⟨z,ok y hy⟩) (fun h => h.1 ⟨z,g⟩)
  change Y.card ≤ _
  rw [add_mul]
  have := card_sdiff_add_card_eq_card st
  omega

end Rainbow.Hinge
