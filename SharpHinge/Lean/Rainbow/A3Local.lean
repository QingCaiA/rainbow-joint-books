import Rainbow.CrossTier

/-! Adapt the one-view estimate to a selected set of failed pairs.
Then control disagreement in a locally measured set of observers. -/
open Finset
namespace Rainbow.Hinge.A3
open Book Canopy Defect
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z : Finset V} {c : V → V → C} {B D : Finset C} {x y z w : V}
  {b A q m d h a : ℕ}

theorem weakDegree (H : Caps c S B b A) {R : V → V → Prop} (P : LocalBarrier c q R) (hx : x ∈ S)
    (sy : Y ⊆ S) (ok : ∀ y ∈ Y, x ≠ y ∧ c x y ∈ B ∧ R x y) :
    Y.card ≤ factor q * b := by
  have lit (y) (hy : y ∈ Y) : Light c S b x y :=
    ⟨(ok y hy).1,degree_bound H.sym hx (H.small _ (ok y hy).2.1)⟩
  have bound := fibres (Y := Y) (P.rank x) (m := 3*q*b + 2*(q*b+b+1)) (by
    intro T st same
    let g (y u : V) := y = u ∨ c x u ∈ P.L x y ∨ c y u = c x y
    refine local_bound H (st.trans sy) (by rw [← sq]; exact H.sq) (P.L x)
      (fun y _ => P.bound _ _) g ?_ ?_
    · intro y hy
      have a := banned T x (P.L x y)
        (light_cap (st.trans sy) (fun u hu => lit u (st hu)))
      have l := degree_bound H.sym (sy (st hy)) (H.small _ (ok y (st hy)).2.1)
      apply le_trans (card_le_card (show sel T (g y) ⊆ insert y
        (sel T (fun u => c x u ∈ P.L x y) ∪ nbr c S {c x y} y) from ?_))
      · exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
          (Nat.add_le_add (a.trans (Nat.mul_le_mul_right _ (P.bound _ _))) l)) _)
      intro u hu
      obtain ⟨tu,e|e|e⟩ := mem_sel.mp hu
      · exact mem_insert.mpr (.inl e.symm)
      · exact mem_insert_of_mem (mem_union_left _ (mem_sel.mpr ⟨tu,e⟩))
      by_cases yu : y = u
      · exact mem_insert.mpr (.inl yu.symm)
      exact mem_insert_of_mem (mem_union_right _ (mem_nbr.mpr ⟨sy (st tu),yu,mem_singleton.mpr e⟩))
    intro y hy u hu ng gn
    have yu : y ≠ u := fun e => ng (.inl e)
    refine ⟨yu,?_⟩
    rcases P.cover x y u (ok y (st hy)).2.2 (ok u (st hu)).2.2 (lit _ (st hy)).1 (lit _ (st hu)).1 yu (same y hy u hu) with l|l|l
    · exact (ng (.inr (.inl l))).elim
    · exact l
    exact (gn (.inr (.inr ((H.sym u y).trans l)))).elim)
  rw [Fintype.card_fin] at bound
  apply bound.trans
  unfold factor
  linarith only [Nat.mul_le_mul_left q H.pos,Nat.zero_le (q^3*b),Nat.zero_le (q^2*b),
    Nat.zero_le (q*b),Nat.zero_le b]

def twin (c : V → V → C) (d : ℕ) (x z : V) : Prop :=
  x ≠ z ∧ c x z ∈ (univ : Finset C) ∧ c x z ∈ ink c d x ∧ c x z ∈ ink c d z

def stuck (c : V → V → C) (S : Finset V) (B : Finset C) (d m : ℕ) (x y : V) : Prop :=
  Incoming c S m B y x ∧ ¬ Deep c d x (d+1) y ∧ ¬ Deep c d y (d+1) x

theorem stuckRow (H : Caps c S B b A) (hx : x ∈ S) :
    count S (stuck c S B d m x) ≤ factor (d+1)*b := by
  obtain ⟨P⟩ := localObstruction (c:=c) (d:=d)
    (fun u v => ¬ Deep c d u (d+1) v) (fun _ _ p => p)
  apply weakDegree H P hx (fun _ e => (mem_sel.mp e).1)
  intro y hy
  obtain ⟨_,⟨l,g⟩,f,_⟩ := mem_sel.mp hy
  exact ⟨l.1,g,f⟩

theorem stuckCol (H : Caps c S B b A) (hy : y ∈ S) :
    count S (fun x => stuck c S B d m x y) ≤ factor (d+1)*b := by
  obtain ⟨P⟩ := localObstruction (c:=c) (d:=d)
    (fun u v => ¬ Deep c d u (d+1) v) (fun _ _ p => p)
  apply weakDegree H P hy (fun _ e => (mem_sel.mp e).1)
  intro x hx
  obtain ⟨_,⟨l,g⟩,_,f⟩ := mem_sel.mp hx
  exact ⟨l.1.symm,by rw [H.sym];exact g,f⟩

def Uniform (c : V → V → C) (d : ℕ) (Z : Finset V) : Prop :=
  ∀ y ∈ Z, ∀ z ∈ Z, Hot c d y → Hot c d z

theorem localSplit (H : Caps c S B b A) (bad : Absent c d) (hd : 3 ≤ d)
    (hs : A ≤ m*m) (pm : 1 ≤ m) (sz : Z ⊆ S) (hom : Uniform c d Z)
    (sy : Y ⊆ Z) (hz : z ∈ Z) (exc : ¬ twin c d x z)
    (hy : ∀ y ∈ Y, stuck c S B d m x y ∧ Light c Z m z y ∧ c x y ≠ c z y) :
    Y.card ≤ errorFactor d*m := by
  let R (u v : V) := ¬ Deep c d u (d+1) v
  obtain ⟨P⟩ := localObstruction (c:=c) (d:=d) R (fun _ _ p => p)
  let T := sel Y (R z)
  have st : T ⊆ Y := fun _ e => (mem_sel.mp e).1
  have v (y) (p : y ∈ Y) : SplitView c Z m x z y := by
    obtain ⟨⟨⟨l,_⟩,_⟩,k,g⟩ := hy y p
    exact ⟨⟨l.1,(card_le_card (filter_subset_filter _ sz)).trans l.2⟩,k,g⟩
  have weak : T.card ≤ factor (d+1)*m := by
    apply localViews (x:=x) (z:=z) H P sz (st.trans sy) hs pm
    · exact fun y p => ⟨(hy y (st p)).1.2.1,(mem_sel.mp p).2⟩
    exact fun y p => ⟨(hy y (st p)).1.1.1,(hy y (st p)).2⟩
  have rem : (Y \ T).card ≤ 2*d*m := by
    by_contra! big
    have ok (y) (p : y ∈ Y \ T) : Deep c d z (d+1) y :=
      of_not_not fun no => (mem_sdiff.mp p).2 (mem_sel.mpr ⟨(mem_sdiff.mp p).1,no⟩)
    have g := promote (x:=z) (z:=x) (sdiff_subset.trans sy) big
      (fun y p => reverseView (v y (mem_sdiff.mp p).1)) ok
    obtain ⟨y,p⟩ := card_pos.mp (Nat.zero_lt_of_lt big)
    obtain ⟨u,r⟩ := hom _ (sy (mem_sdiff.mp p).1) z hz ⟨z,ok y p⟩
    have t := shared (x:=x) (z:=z) (sdiff_subset.trans sy) big
      (fun y p => v y (mem_sdiff.mp p).1)
    exact exc ⟨t.1,mem_univ _,mem_sel.mpr ⟨mem_univ _,z,g,H.sym z x⟩,
      mem_sel.mpr ⟨mem_univ _,u,r,unique bad hd r t⟩⟩
  have := card_sdiff_add_card_eq_card st
  unfold errorFactor
  rw [add_mul,add_mul]
  omega

end Rainbow.Hinge.A3
