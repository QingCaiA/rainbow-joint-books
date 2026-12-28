import Rainbow.Separate

open Finset
namespace Rainbow.Hinge
open Book Canopy Defect
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y : Finset V} {c : V → V → C} {B D : Finset C} {x y z w : V}
  {b A q m d h a : ℕ}

noncomputable def errorFactor (d : ℕ) := factor (d+1) + 2*d + 3

noncomputable def ink (c : V → V → C) (d : ℕ) (x : V) :=
  sel (univ : Finset C) (fun i => ∃ u, Deep c d u (d+1) x ∧ c u x = i)

theorem single (bad : Absent c d) (hd : 3 ≤ d) (x : V) : (ink c d x).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨_,u,p,rfl⟩ := mem_sel.mp hi
  obtain ⟨_,v,t,rfl⟩ := mem_sel.mp hj
  exact unique bad hd p (reduceDeep (by omega) t)

theorem hot_pairs (H : Caps c S B b A) (bad : Absent c d) (hd : 3 ≤ d)
    (all : ∀ x ∈ S, Hot c d x) (hs : A ≤ m*m) :
    (∑ x ∈ S, ∑ z ∈ S, count S (SplitView c S m x z)) ≤
      S.card * S.card * (errorFactor d*m) := by
  let R (x z : V) := x ≠ z ∧ c x z ∈ (univ : Finset C) ∧
    c x z ∈ ink c d x ∧ c x z ∈ ink c d z
  have cost : (∑ x ∈ S, count S (R x)) ≤ 3*S.card*1*m :=
    both Subset.rfl (ink c d) (fun i _ => H.all i) (fun x _ => single bad hd x) hs
  have step (x) (hx : x ∈ S) (z) (hz : z ∈ S) :
      count S (SplitView c S m x z) ≤ 2*d*m + if R x z then S.card else 0 := by
    split_ifs with r
    · exact (card_le_card (filter_subset ..)).trans (Nat.le_add_left ..)
    rw [add_zero]
    by_contra! big
    let Y := sel S (SplitView c S m x z)
    have sub : Y ⊆ S := fun _ e => (mem_sel.mp e).1
    have f := shared (x:=x) (z:=z) sub big (fun _ e => (mem_sel.mp e).2)
    have g := shared (x:=z) (z:=x) sub big (fun _ e => reverseView (mem_sel.mp e).2)
    obtain ⟨u,pu⟩ := all _ hx
    obtain ⟨v,pv⟩ := all _ hz
    exact r ⟨f.1,mem_univ _,mem_sel.mpr ⟨mem_univ _,u,pu,(unique bad hd pu g).trans (H.sym z x)⟩,
      mem_sel.mpr ⟨mem_univ _,v,pv,unique bad hd pv f⟩⟩
  have e := sum_le_sum (fun x hx => sum_le_sum (step x hx))
  have aux (x : V) : (∑ z ∈ S, if R x z then S.card else 0) = count S (R x)*S.card := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    congr 2
    ext
    simp only [mem_filter,mem_sel]
  simp only [sum_add_distrib,aux,sum_const,smul_eq_mul] at e
  change (∑ x ∈ S, ∑ z ∈ S, count S (SplitView c S m x z)) ≤
    S.card*(S.card*(2*d*m)) + ∑ x ∈ S, count S (R x)*S.card at e
  rw [← sum_mul] at e
  unfold errorFactor
  linarith only [e,Nat.mul_le_mul_right S.card cost,Nat.zero_le (S.card*S.card*factor (d+1)*m)]

noncomputable def load (c : V → V → C) (S : Finset V) (B : Finset C) (m : ℕ)
    (R : V → V → Prop) (x : V) := count S (fun y => R x y ∧ Incoming c S m B y x)

/-- A small incoming edge which has many alternatives can be charged to
the ordered pairs observing it. The other columns are handled by focus. -/
theorem residual (H : Caps c S B b A) (pm : 1 ≤ m) (ph : 1 ≤ h)
    (mh : S.card*(2*A) ≤ h*m*m) (hb : h ≤ b) (R : V → V → Prop)
    (total : (∑ x ∈ S, ∑ z ∈ S, count S (fun y => R x y ∧ SplitView c S m x z y))
      ≤ S.card*h*h) :
    (∑ x ∈ S, load c S B m R x) ≤ 24*b*b + S.card*h := by
  let Q (y : V) := ∃ i ∈ B, count S (fun z => Light c S m z y ∧ c z y ≠ i) < 2*h
  let T := sel S Q
  have small := focused (T:=T) H (fun _ e => mem_sel.mp e) pm mh hb
  have tt : (∑ y ∈ T, count S (Incoming c S m B y)) ≤ 8*b*(3*b) :=
    (times T (3*b) small.2).trans (Nat.mul_le_mul_right _ small.1)
  rw [swap_count T S] at tt
  have step (x) (_ : x ∈ S) :
      load c S B m R x * h ≤ count T (fun y => Incoming c S m B y x)*h +
        ∑ z ∈ S, count S (fun y => R x y ∧ SplitView c S m x z y) := by
    let L := sel S (fun y => R x y ∧ Incoming c S m B y x)
    let U := L \ T
    have high (y) (hy : y ∈ U) :
        h ≤ count S (fun z => R x y ∧ SplitView c S m x z y) := by
      obtain ⟨e,no⟩ := mem_sdiff.mp hy
      obtain ⟨sy,r,g,i⟩ := mem_sel.mp e
      have good : 2*h ≤ count S (fun z => Light c S m z y ∧ c z y ≠ c x y) :=
        le_of_not_gt (fun l => no (mem_sel.mpr ⟨sy,_,i,l⟩))
      exact (show h ≤ 2*h by omega).trans (good.trans
        (smaller (fun _ _ a => ⟨r,g,a.1,a.2.symm⟩)))
    have e := below U h high
    rw [swap_count U S (fun y z => R x y ∧ SplitView c S m x z y)] at e
    have sub : U ⊆ S := sdiff_subset.trans (show L ⊆ S from fun _ g => (mem_sel.mp g).1)
    have sum : U.card*h ≤ ∑ z ∈ S, count S (fun y => R x y ∧ SplitView c S m x z y) :=
      e.trans (sum_le_sum (fun _ _ => card_le_card (fun _ g => mem_sel.mpr ⟨sub (mem_sel.mp g).1,(mem_sel.mp g).2⟩)))
    have bd : L.card ≤ count T (fun y => Incoming c S m B y x) + U.card := by
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro y hy
      by_cases a : y ∈ T
      · exact mem_union_left _ (mem_sel.mpr ⟨a,(mem_sel.mp hy).2.2⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨hy,a⟩)
    exact (Nat.mul_le_mul_right h bd).trans (by rw [add_mul];exact Nat.add_le_add_left sum _)
  have all := sum_le_sum step
  rw [sum_add_distrib,← sum_mul,← sum_mul] at all
  apply Nat.le_of_mul_le_mul_right _ ph
  linarith only [all,total,Nat.mul_le_mul_right h tt]

end Rainbow.Hinge
