import Rainbow.A3Band

/-! The charge is directional. We collect the two endpoint claims only
after excluding rows of small mass and colours with large stars. -/
open Finset
namespace Rainbow.Hinge.A3
open Book Canopy Defect
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z : Finset V} {c : V → V → C} {B D : Finset C} {x y z w : V}
  {b A q m d h a t r s : ℕ}

noncomputable def zone (c : V → V → C) (S W : Finset V) (d b : ℕ) (z : V) (h : ℕ) :=
  trouble c S d b ∪ aligned c S W z h

noncomputable def localList (P : Locks c d) (W : Finset V) (h : ℕ) (z x : V) :=
  ((popular W (P.L x) h ∪ P.F x z) ∪ P.F z x) ∪ ink c d x

noncomputable def hotList (P : Locks c d) (S : Finset V) (b : ℕ) (x : V) :=
  popular (pool c S d) (P.L x) b

noncomputable def lengthLocal (d : ℕ) := mult d*d+d+d+1

theorem lenLocal (P : Locks c d) (u : Band c S B d a m h z W)
    (bad : Absent c d) (hd : 3 ≤ d) (x : V) :
    (localList P W h z x).card ≤ lengthLocal d := by
  have k := popSize P u.upper (u.pos.trans (u.am.trans u.mh)) x
  exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add k (P.brief x z)))
      (P.brief z x))) (single bad hd x))

theorem avoidRare (K : Caps c S D a A) (bad : Absent c d) (hd : 3 ≤ d)
    (sy : y ∈ S) (ny : ¬ rare c S d a z y) (f : Deep c d z (d+1) y) :
    a < (nbr c S {c z y} y).card ∧ c z y ∉ D := by
  have g : c y z ∈ ink c d y := by
    rw [K.sym y z]
    exact fullInk bad hd ⟨z,f⟩ (reduceDeep (by omega) f)
  have l : a < (nbr c S {c z y} y).card := by
    by_contra! low
    exact ny ⟨⟨⟨f.1.symm,by rw [K.sym y z];exact low⟩,mem_univ _⟩,g⟩
  exact ⟨l,fun i => not_le_of_gt l (degree_bound K.sym sy (K.small _ i))⟩

theorem oneEnd (P : Locks c d) (H : Caps c S B b A) (K : Caps c S D a A)
    (bad : Absent c d) (hd : 3 ≤ d) (ab : a ≤ b)
    (u : Band c S B d a m h z W)
    (sx : x ∈ S) (sy : y ∈ S) (e : dotD c D x y)
    (nx : ¬ (x ∈ zone c S W d b z h ∧ expend c D d x y))
    (ny : ¬ (y ∈ zone c S W d b z h ∧ expend c D d y x))
    (ry : ¬ rare c S d a z y) :
    c x y ∈ hotList P S b x ∪ localList P W h z x ∨
      Debt c S b (hotList P S b) x y ∨ Debt c S a (localList P W h z) x y := by
  have rev := swapD K e
  have inLocal : ∀ i, i ∈ localList P W h z x → i ∈ hotList P S b x ∪ localList P W h z x :=
    fun _ p => mem_union_right _ p
  by_cases p : Hot c d x ∧ Hot c d y
  · have j : x ∉ trouble c S d b := fun l => nx ⟨mem_union_left _ l,e,.inl p.1⟩
    have k : y ∉ trouble c S d b := fun l => ny ⟨mem_union_left _ l,rev,.inl p.2⟩
    rcases hotEntry P K bad hd ab sx sy p.1 p.2 j k e with l|l
    · exact .inl (mem_union_left _ l)
    exact .inr (.inl l)
  by_cases yU : y ∈ aligned c S W z h
  · have g : Deep c d y (d+1) x :=
      of_not_not fun f => ny ⟨mem_union_right _ yU,rev,.inr f⟩
    exact .inl (inLocal _ (mem_union_right _
      (mem_sel.mpr ⟨mem_univ _,y,g,K.sym y x⟩)))
  by_cases xU : x ∈ aligned c S W z h
  · have cold : ¬ Hot c d x := fun f => nx ⟨mem_union_right _ xU,e,.inl f⟩
    have g : Deep c d x (d+1) y :=
      of_not_not fun f => nx ⟨mem_union_right _ xU,e,.inr f⟩
    have zy : z ≠ y := fun l => bandCold u (l.symm ▸ (show Hot c d y from ⟨x,g⟩))
    have diff : c x y ≠ c z y := by
      intro eq
      have small := degree_bound K.sym sy (K.small _ e.2)
      refine ry ⟨⟨⟨zy.symm,?_⟩,mem_univ _⟩,?_⟩
      · rw [K.sym y z,← eq]
        exact small
      rw [K.sym y z,← eq]
      exact mem_sel.mpr ⟨mem_univ _,x,g,rfl⟩
    have high := repeated H K bad u sy yU sx e cold g diff
    have f : ¬ Deep c d x (d+1) z := fun k => bandCold u ⟨x,k⟩
    have l (i) (v : i ∈ P.F x z) : i ∈ localList P W h z x :=
      mem_union_left _ (mem_union_left _ (mem_union_right _ v))
    rcases (P.many x z y f g zy).resolve_left diff with i|i
    · exact .inl (inLocal _ (l _ i))
    exact .inr (.inr ⟨_,l _ i,high⟩)
  by_cases high : ∃ i, Star c W h y i
  · have l (i) (v : i ∈ popular W (P.L x) h) : i ∈ localList P W h z x :=
      mem_union_left _ (mem_union_left _ (mem_union_left _ v))
    have ah := u.am.trans u.mh
    rcases starEntry P K (fun _ j => (fromBand u j).1)
        (alignedOne u bad hd sx xU) ah sy high e with j|⟨i,hi,v⟩
    · exact .inl (inLocal _ (l _ j))
    exact .inr (.inr ⟨_,l _ hi,ah.trans v⟩)
  have g := rise u sy yU high
  have f : ¬ Deep c d z (d+1) x := fun k => p ⟨⟨z,k⟩,⟨z,g⟩⟩
  obtain ⟨r,nd⟩ := avoidRare K bad hd sy ry g
  have diff : c z y ≠ c x y := fun eq => nd (eq.symm ▸ e.2)
  have l (i) (v : i ∈ P.F z x) : i ∈ localList P W h z x :=
    mem_union_left _ (mem_union_right _ v)
  rcases (P.many z x y f g e.1).resolve_left diff with i|i
  · exact .inr (.inr ⟨_,l _ i,r.le⟩)
  exact .inl (inLocal _ (l _ i))

end Rainbow.Hinge.A3
