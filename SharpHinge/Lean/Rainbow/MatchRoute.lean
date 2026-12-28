import Rainbow.MatchCold
import Rainbow.MatchLayers

namespace Rainbow.Hinge.Match
open Finset Book Canopy Defect A3
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z I : Finset V} {c : V → V → C} {B D : Finset C} {x y z w v : V}
  {b A q m d h a t r s l : ℕ}

theorem route (P : Locks c d) (H : Caps c S B b A) (K : Caps c S D a A)
    (bad : Absent c d) (hd : 3 ≤ d) (ab : a ≤ b)
    (u : Band c S B d a b h z W)
    (sx : x ∈ S) (sy : y ∈ S) (e : dotD c D x y)
    (nx : ¬ (x ∈ zone c S W d b z h ∧ expend c D d x y))
    (ny : ¬ (y ∈ zone c S W d b z h ∧ expend c D d y x))
    (ry : ¬ rare c S d a z y) :
    c x y ∈ localList P W h z x ∨ Debt c S b (localList P W h z) x y ∨
      (Hot c d x ∧ Hot c d y) ∨
      ((¬ Hot c d x ∧ x ∉ aligned c S W z h) ∧ Target c S W d a b h z y) := by
  have rev := swapD K e
  by_cases p : Hot c d x ∧ Hot c d y
  · exact .inr (.inr (.inl p))
  by_cases yU : y ∈ aligned c S W z h
  · have g : Deep c d y (d+1) x :=
      of_not_not fun f => ny ⟨mem_union_right _ yU,rev,.inr f⟩
    exact .inl (mem_union_right _
      (mem_sel.mpr ⟨mem_univ _,y,g,K.sym y x⟩))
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
    have K' : Caps c S D b A :=
      ⟨K.sym,H.pos,H.sq,K.all,fun i p => (K.small i p).trans (Nat.mul_le_mul_left _ ab)⟩
    have u' : Band c S B d b b h z W := ⟨u.same,le_rfl,u.mh,H.pos,u.ample,u.upper⟩
    have high := repeated H K' bad u' sy yU sx e cold g diff
    have f : ¬ Deep c d x (d+1) z := fun k => bandCold u ⟨x,k⟩
    have l (i) (v : i ∈ P.F x z) : i ∈ localList P W h z x :=
      mem_union_left _ (mem_union_left _ (mem_union_right _ v))
    rcases (P.many x z y f g zy).resolve_left diff with i|i
    · exact .inl (l _ i)
    exact .inr (.inl ⟨_,l _ i,high⟩)
  by_cases high : ∃ i, 4*h < (nbr c W {i} y).card
  · have l (i) (v : i ∈ popular W (P.L x) h) : i ∈ localList P W h z x :=
      mem_union_left _ (mem_union_left _ (mem_union_left _ v))
    have ah := u.am.trans u.mh
    rcases entry4 P K (fun _ j => (fromBand u j).1)
        (alignedOne u bad hd sx xU) ah sy high e with j|⟨i,hi,v⟩
    · exact .inl (l _ j)
    exact .inr (.inl ⟨_,l _ hi,u.mh.trans v⟩)
  have low : Calm c W h y := fun i => le_of_not_gt (fun l => high ⟨i,l⟩)
  have g := climb u sy yU low
  have f : ¬ Deep c d z (d+1) x := fun k => p ⟨⟨z,k⟩,⟨z,g⟩⟩
  obtain ⟨r,nd⟩ := avoidRare K bad hd sy ry g
  by_cases sm : (nbr c S {c z y} y).card ≤ b
  · exact .inr (.inr (.inr ⟨⟨fun hx => p ⟨hx,z,g⟩,xU⟩,yU,low,r,sm⟩))
  have diff : c z y ≠ c x y := fun eq => nd (eq.symm ▸ e.2)
  have l (i) (v : i ∈ P.F z x) : i ∈ localList P W h z x :=
    mem_union_left _ (mem_union_right _ v)
  rcases (P.many z x y f g e.1).resolve_left diff with i|i
  · exact .inr (.inl ⟨_,l _ i,le_of_not_ge sm⟩)
  exact .inl (l _ i)

end Rainbow.Hinge.Match
