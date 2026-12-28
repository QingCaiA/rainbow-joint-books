import Rainbow.A3Hot

/-! A large ready row can be used as a common set of hot observers.
All short lists below are chosen before the two endpoints of a charged edge. -/
open Finset
namespace Rainbow.Hinge.A3
open Book Canopy Defect
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z : Finset V} {c : V → V → C} {B D : Finset C} {x y z w : V}
  {b A q m d h a t r s : ℕ}

noncomputable def mult (d : ℕ) := 64*(d+1)

structure Band (c : V → V → C) (S : Finset V) (B : Finset C)
    (d a m h : ℕ) (z : V) (W : Finset V) : Prop where
  same : W = rows c S B d m z
  am : a ≤ m
  mh : m ≤ h
  pos : 1 ≤ a
  ample : 32*(d+1)*h ≤ W.card
  upper : W.card ≤ mult d * h

def agrees (c : V → V → C) (z x w : V) := x ≠ w ∧ c x w = c z w

noncomputable def aligned (c : V → V → C) (S W : Finset V) (z : V) (h : ℕ) :=
  sel S fun x => h < count W (agrees c z x)

def rare (c : V → V → C) (S : Finset V) (d a : ℕ) (z x : V) :=
  Incoming c S a univ z x ∧ c x z ∈ ink c d x

theorem alignedSize (H : Caps c S B b A) (u : Band c S B d a m h z W) :
    (aligned c S W z h).card ≤ mult d * b := by
  let T := aligned c S W z h
  have st : T ⊆ S := fun _ p => (mem_sel.mp p).1
  have e : T.card*h ≤ ∑ x ∈ T, count W (agrees c z x) :=
    below T _ (fun _ p => (mem_sel.mp p).2.le)
  rw [swap_count T W (agrees c z)] at e
  have f (w : V) (hw : w ∈ W) : count T (fun x => agrees c z x w) ≤ b := by
    rw [u.same] at hw
    obtain ⟨sw,_,_,i⟩ := mem_sel.mp hw
    apply le_trans _ (degree_bound H.sym sw (H.small _ i.2))
    apply card_le_card
    intro x p
    obtain ⟨tx,ne,eq⟩ := mem_sel.mp p
    exact mem_nbr.mpr ⟨st tx,ne.symm,mem_singleton.mpr ((H.sym w x).trans eq)⟩
  change T.card ≤ _
  apply Nat.le_of_mul_le_mul_right _ (u.pos.trans (u.am.trans u.mh))
  linarith only [e,times W _ f,Nat.mul_le_mul_right b u.upper]

theorem fromBand (u : Band c S B d a m h z W) (hw : w ∈ W) :
    w ∈ S ∧ Ready c S B d m z w := by
  rw [u.same] at hw
  exact mem_sel.mp hw

theorem bandWide (u : Band c S B d a m h z W) : 12*m < W.card := by
  have f := u.ample
  rw [mul_assoc,add_mul,one_mul] at f
  have := u.am
  have := u.pos
  have := u.mh
  omega

theorem bandCold (u : Band c S B d a m h z W) : ¬ Hot c d z := by
  obtain ⟨w,p⟩ := card_pos.mp (Nat.zero_lt_of_lt (bandWide u))
  exact (fromBand u p).2.1

theorem alignedLow (sx : x ∈ S) (nx : x ∉ aligned c S W z h) :
    count W (agrees c z x) ≤ h := le_of_not_gt fun g => nx (mem_sel.mpr ⟨sx,g⟩)

theorem alignedOne (u : Band c S B d a m h z W) (bad : Absent c d) (hd : 3 ≤ d)
    (sx : x ∈ S) (nx : x ∉ aligned c S W z h) :
    count W (fun w => Deep c d x 1 w) ≤ h := by
  apply le_trans _ (alignedLow sx nx)
  apply smaller
  intro w p f
  exact ⟨f.1,(unique bad hd (fromBand u p).2.2.1 f).symm⟩

theorem rise (u : Band c S B d a m h z W) (sy : y ∈ S)
    (ny : y ∉ aligned c S W z h) (none : ¬ ∃ i, Star c W h y i) :
    Deep c d z (d+1) y := by
  let T := sel W (fun w => y ≠ w ∧ c z w ≠ c y w)
  have st : T ⊆ W := fun _ p => (mem_sel.mp p).1
  have lim : W.card ≤ T.card + count W (agrees c z y) + 1 := by
    apply le_trans _ (Nat.add_le_add_right (card_union_le _ _) _)
    apply le_trans _ (card_insert_le y _)
    apply card_le_card
    intro w p
    by_cases e : y = w
    · exact mem_insert.mpr (.inl e.symm)
    apply mem_insert_of_mem
    by_cases g : c z w = c y w
    · exact mem_union_right _ (mem_sel.mpr ⟨p,e,g.symm⟩)
    exact mem_union_left _ (mem_sel.mpr ⟨p,e,g⟩)
  have big : 2*d*(10*h) < T.card := by
    have ph := u.pos.trans (u.am.trans u.mh)
    linarith only [lim,alignedLow sy ny,u.ample,ph,Nat.zero_le (d*h)]
  apply promote st big _ (fun w p => (fromBand u (st p)).2.2.1)
  intro w p
  obtain ⟨hw,ne,diff⟩ := mem_sel.mp p
  have f := (fromBand u hw).2.2.2.1
  have sw : W ⊆ S := fun _ k => (fromBand u k).1
  have l : (nbr c W {c z w} z).card ≤ m :=
    (card_le_card (filter_subset_filter _ sw)).trans f.2
  have := u.mh
  exact ⟨⟨f.1,by omega⟩,⟨ne,le_of_not_gt (fun g => none ⟨_,g⟩)⟩,diff⟩

theorem repeated (H : Caps c S B b A) (K : Caps c S D a A) (bad : Absent c d)
    (u : Band c S B d a m h z W) (sy : y ∈ S) (ny : y ∉ aligned c S W z h)
    (sx : x ∈ S) (edge : dotD c D x y) (cold : ¬ Hot c d x) (g : Deep c d x (d+1) y)
    (diff : c x y ≠ c z y) :
    a ≤ (nbr c S {c z y} y).card := by
  have k : Caps c S D m A :=
    ⟨K.sym,u.pos.trans u.am,K.sq.trans (Nat.pow_le_pow_left u.am _),K.all,
      fun i p => (K.small _ p).trans (Nat.mul_le_mul_left _ u.am)⟩
  have l : Light c S m x y := ⟨edge.1,by
    exact (degree_bound K.sym sx (K.small _ edge.2)).trans u.am⟩
  have hy : y ∈ rows c S D d m x := mem_sel.mpr ⟨sy,cold,g,l,edge.2⟩
  have big := bandWide u
  rw [u.same] at big
  have ne : y ≠ z := fun e => bandCold u (e ▸ (show Hot c d y from ⟨x,g⟩))
  apply le_of_not_gt
  intro low
  have lit : Light c S m y z := ⟨ne,by rw [H.sym y z];exact low.le.trans u.am⟩
  have e := switch H k bad (le_refl m) (u.pos.trans u.am) big hy diff lit
  rw [← u.same] at e
  change W.card ≤ 2*count W (agrees c z y) at e
  have ph := u.pos.trans (u.am.trans u.mh)
  linarith only [alignedLow sy ny,e,u.ample,ph,Nat.zero_le (d*h)]

end Rainbow.Hinge.A3
