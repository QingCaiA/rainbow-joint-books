import Rainbow.LocalViews
import Rainbow.Profiles

open Finset
namespace Rainbow.Hinge
open Book Canopy Defect
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y : Finset V} {c : V → V → C} {B D : Finset C} {x y z w : V}
  {b A q m d h a : ℕ}

def Hot (c : V → V → C) (d : ℕ) (y : V) := ∃ x, Deep c d x (d+1) y

/-- The edges xy, zy, zw, yw start a book at xy and a cone at z. -/
structure Seed (c : V → V → C) (d : ℕ) (x y z w : V) : Prop where
  book : Deep c d x 1 y
  cone : Deep c d z d w
  xz : x ≠ z
  xw : x ≠ w
  zy : z ≠ y
  yw : y ≠ w
  diff : c x y ≠ c z y
  one : c z w ≠ c x y
  two : c z w ≠ c z y
  three : c y w ≠ c x y
  four : c y w ≠ c z y
  five : c z w ≠ c y w
  choice : Deep c d x d y ∨ Deep c d z d y

def Absent (c : V → V → C) (d : ℕ) := ¬ ∃ x y z w, Seed c d x y z w

lemma neDeep {j : ℕ} (g : Deep c d x j y) : x ≠ y := by
  cases j
  · exact g
  exact g.1

theorem unique (bad : Absent c d) (hd : 3 ≤ d)
    (p : Deep c d x (d+1) y) (r : Deep c d z 1 y) : c x y = c z y := by
  by_contra e
  obtain ⟨w,l,yw,dif,one,two⟩ := p.2 {c z y,c x y,c x z}
    (by have u := card_insert_le (c z y) {c x y,c x z}
        have v := card_insert_le (c x y) {c x z}
        rw [card_singleton] at v
        omega)
  simp only [mem_insert,mem_singleton,not_or] at one two
  exact bad ⟨z,y,x,w,⟨r,l,fun eq => e (by rw [eq]),fun eq => one.2.2 (by rw [eq]),
    p.1,yw,Ne.symm e,one.1,one.2.1,two.1,two.2.1,dif,.inr (descend p)⟩⟩

end Rainbow.Hinge
