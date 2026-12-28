import Rainbow.Certificates
import Rainbow.Variants

namespace Rainbow.Hinge.Nine
open Finset Graph Defect Joint Cone Overlap
open Overlap.Example (V X A B side)

abbrev C := Variants.G true

theorem caseC :
    JointGap C X ∧ Superlinear C X ∧ ¬ LinearGrowth C X ∧ Stars C X ∧ ¬ Positive C X := by
  obtain ⟨inter,sa,sb,_⟩ := Example.parts
  obtain ⟨_,da,db,ca,cb,sep⟩ := Variants.data true
  have t := dichotomy (Variants.sym true) (Variants.loop true) inter sep
    (by omega) (by omega) (by omega) (by omega)
  have l := centre_leaves (Variants.sym true) (Variants.loop true) Variants.slots
    (A:=A) subset_union_left ((ca 6).mpr rfl)
  have r := centre_leaves (Variants.sym true) (Variants.loop true) Variants.slots
    (A:=B) subset_union_right ((cb 8).mpr (.inl rfl))
  have ok : Arm C A B 8 := ⟨6,7,(ca 6).mpr rfl,by decide,l,(cb 8).mpr (.inl rfl),
    (cb 7).mpr (.inr ⟨rfl,rfl⟩),by decide,r,.inr (by decide)⟩
  have gap := t.2.2 (.inl ok)
  have sup := (weaken gap).super
  exact ⟨gap,sup,sup.excludes,((three_tests (Variants.sym true) (Variants.loop true) inter sep
    (by omega) (by omega) (by omega) (by omega)).mp sup).2.2,Variants.unresolved_test⟩

/-- Replace edge 12 by 18, leaving the three-page book untouched. -/
def D (x y : V) :=
  (C x y ∧ ¬ ((x=1 ∧ y=2) ∨ (x=2 ∧ y=1))) ∨ (x=1 ∧ y=8) ∨ (x=8 ∧ y=1)

noncomputable instance dDec : DecidableRel D := by
  intro x y
  unfold D C
  infer_instance

theorem sym : ∀ x y, D x y → D y x := by decide
theorem loop : ∀ x, ¬ D x x := by decide
private lemma thin (T : Finset V)
    (h : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≤ y → x ≤ z → D x y → D x z → y = z) :
    Leaves D T := by
  intro U sub ne
  obtain ⟨x,hx,lo⟩ := exists_min_image U id ne
  exact ⟨x,hx,fun i hi j hj => h _ (sub hx) _ (sub hi) _ (sub hj) (lo _ hi) (lo _ hj)⟩

theorem branches : OverlapCut D X := by
  let U : Finset V := {0,1,2}
  refine ⟨6,by decide,8,by decide,by decide,?_,
    ⟨2,by decide,by decide,by decide⟩,U,
    ⟨by decide,by decide,?_,?_,?_,?_,?_⟩⟩
  · exact thin _ (by decide)
  · decide
  · decide
  · decide
  · decide
  exact thin _ (by decide)

theorem back : ∃ r M, Back X D r M := by
  obtain ⟨a,ha,b,hb,e,f,_,p⟩ := branches
  exact build_back sym loop (.inr ⟨a,ha,b,hb,e,f,p⟩)

theorem slots : Slot X D side Fin.val := by
  intro x _ y _ z _ a b h k e
  have f : ∀ x y z : V, D x y → D x z → x.val ≤ y.val → x.val ≤ z.val →
      (side x && side y) = (side x && side z) → y = z := by decide
  exact f x y z a b h k e

/-- The standard two-neighbours argument from Rainbow.Ordered, here using
the minimum numbered member of the cycle itself. -/
private lemma no_cycle {T : Finset V} (sub : T ⊆ X)
    (same : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x.val ≤ y.val → x.val ≤ z.val →
      (side x && side y) = (side x && side z)) : ¬ HasCycle D T := by
  rintro ⟨l,f,p⟩
  obtain ⟨x,hx,lo⟩ := exists_min_image _ Fin.val
    (show ((range l).image f).Nonempty from
      ⟨f 0,mem_image_of_mem _ (mem_range.mpr (by have := p.1; omega))⟩)
  obtain ⟨a,b,d,ea,eb⟩ := p.two hx
  obtain ⟨ha,_,ga⟩ := p.arc ea
  obtain ⟨_,hb,gb⟩ := p.arc eb
  exact d (slots _ (sub (p.sub hx)) _ (sub (p.sub ha)) _ (sub (p.sub hb))
    (sym _ _ ga) gb (lo _ ha) (lo _ hb)
    (same _ (p.sub hx) _ (p.sub ha) _ (p.sub hb) (lo _ ha) (lo _ hb)))

theorem ordered : OrderedSplit X D := by
  let L := X.filter (fun x => x.val < 6)
  have sub : L ⊆ X := filter_subset ..
  have yes (x) (hx : x ∈ L) : side x = true := by
    have d := (mem_filter.mp hx).2
    simp only [side,decide_eq_true_eq]
    omega
  have late (x) (hx : x ∈ X \ L) : 6 ≤ x.val :=
    le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  refine ⟨L,sub,no_cycle sub ?_,no_cycle sdiff_subset ?_,?_⟩
  · intro x _ y hy z hz _ _
    rw [yes _ hy,yes _ hz]
  · intro x hx y _ z _ a b
    by_cases h : x.val = 8
    · have ey : y.val = 8 := le_antisymm (Nat.le_of_lt_succ y.isLt) (h ▸ a)
      have ez : z.val = 8 := le_antisymm (Nat.le_of_lt_succ z.isLt) (h ▸ b)
      rw [Fin.ext (ey.trans ez.symm)]
    have e : side x = false := by
      have := late _ hx
      simp only [side,decide_eq_false_iff_not]
      omega
    simp [e]
  intro T st ne
  obtain ⟨x,hx,lo⟩ := exists_min_image T Fin.val ne
  have inc : T ∪ (X \ L) ⊆ X := union_subset (st.trans sub) sdiff_subset
  have low (y) (hy : y ∈ T ∪ (X \ L)) : x.val ≤ y.val := by
    rcases mem_union.mp hy with a|a
    · exact lo y a
    exact (mem_filter.mp (st hx)).2.le.trans (late y a)
  have two (y) (hy : y ∈ T ∪ (X \ L)) (z) (hz : z ∈ T ∪ (X \ L))
      (a : D x y) (b : D x z) (e : side y = side z) : y = z :=
    slots x (sub (st hx)) y (inc hy) z (inc hz) a b (low y hy) (low z hz) (by rw [e])
  refine ⟨x,hx,?_,?_⟩
  · intro y hy z hz a b
    exact two y (mem_union_left _ hy) z (mem_union_left _ hz) a b
      ((yes _ (st hy)).trans (yes _ (st hz)).symm)
  intro a ha b hb d hd g h i
  have pigeon : side a = side b ∨ side a = side d ∨ side b = side d := by
    cases side a <;> cases side b <;> cases side d <;> simp
  exact pigeon.imp (two a ha b hb g h) (Or.imp (two a ha d hd g i) (two b hb d hd h i))

theorem degree : DegeneracyTwo D X := by
  constructor
  · intro T sub ne
    obtain ⟨x,hx,lo⟩ := exists_min_image T Fin.val ne
    refine ⟨x,hx,?_⟩
    rw [show 2 = (univ : Finset Bool).card by decide]
    refine card_le_card_of_injOn (fun y => side x && side y) (fun _ _ => mem_univ _) ?_
    intro y hy z hz eq
    obtain ⟨ty,xy⟩ := mem_filter.mp hy
    obtain ⟨tz,xz⟩ := mem_filter.mp hz
    exact slots x (sub hx) y (sub ty) z (sub tz) xy xz (lo y ty) (lo z tz) eq
  exact ⟨X,Subset.rfl,⟨0,by decide⟩,by decide⟩

theorem obstruction : ¬ Stars D X := by
  apply path sym (b:=7) (j:=8) (a:=6) (t:=1)
  · exact ⟨by decide,by decide,by decide,3,by decide,4,by decide,by decide,by decide,
      by decide,by decide,by decide⟩
  · exact ⟨by decide,by decide,by decide,1,by decide,2,by decide,by decide,by decide,
      by decide,by decide,by decide⟩
  · exact ⟨by decide,by decide,by decide,0,by decide,8,by decide,by decide,by decide,
      by decide,by decide,by decide⟩
  · decide
  decide

set_option maxHeartbeats 1000000 in
theorem caseD :
    X.card = 9 ∧ twiceEdges D X = 28 ∧ twiceEdges D A = 14 ∧ twiceEdges D B = 14 ∧
    DegeneracyTwo D X ∧ Mixed D A B 8 ∧ OverlapCut D X ∧ OrderedSplit X D ∧
    (∃ r M, Back X D r M) ∧ (∃ s r, Slot X D s r) ∧ ¬ Stars D X ∧ ¬ Positive D X ∧
    LinearGrowth D X ∧ ∀ k : ℕ, 1 ≤ k → Graph.Universal X D k (8*k) := by
  have answer := star_linear sym loop obstruction
  refine ⟨by decide,by decide,by decide,by decide,degree,by unfold Mixed Centre;decide,
    branches,ordered,back,⟨_,_,slots⟩,obstruction,?_,answer⟩
  have cy := dense_cycle sym loop (X:=X) (by decide) (by decide)
  exact fun h => (good_gap sym loop cy h).super.excludes answer.1

theorem comparison :
    LinearGrowth Example.G X ∧ LinearGrowth (Variants.G false) X ∧
    Superlinear C X ∧ LinearGrowth D X :=
  ⟨example_linear.1,Variants.linear.1,caseC.2.1,(star_linear sym loop obstruction).1⟩

end Rainbow.Hinge.Nine
