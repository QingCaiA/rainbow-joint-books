import Rainbow.MatchResult

namespace Rainbow.ExactCheck
open Finset Filter Hinge Overlap Defect
open Example (X V)
open Nine (C)
theorem checkFinite {V K : Type*} [DecidableEq V] [DecidableEq K] [Fintype K]
    {c : V → V → K} {S : Finset V} {B D : Finset K} {d t : ℕ}
    (hd : 3 ≤ d) (pt : 4 ≤ t) (size : S.card = t^5)
    (h : Caps c S B (t^4) (t^6)) (k : Caps c S D (t^3) (t^6))
    (b : Match.threshold d*t^8 < mass c S B) (a : Match.threshold d*t^7 < mass c S D) :
    ∃ x y z w, Seed c d x y z w := Match.finite hd pt size h k b a

theorem checkLower :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      ∃ n : ℕ, (k:ℝ)^((5:ℝ)/4) ≤ (L:ℝ)*n ∧ ∃ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches w c → Graph.Copy c X C := Match.forceC

theorem checkOrder :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal X C k n} N ∧
        (k:ℝ)^((5:ℝ)/4) < (L:ℝ)*N ∧ (N:ℝ) ≤ 1281*(k:ℝ)^((5:ℝ)/4) := Match.sharpC

end Rainbow.ExactCheck
