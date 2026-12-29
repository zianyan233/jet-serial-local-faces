import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Insert
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SerialFaces
noncomputable section

variable {D I O : Type} [Fintype D]
/-- A common step that fits all nonnegativity constraints. -/
lemma step (x y : D → ℝ) (hx : ∀ d, 0 ≤ x d)
    (hs : ∀ d, 0 < y d → 0 < x d) :
    ∃ t : ℝ, 0 < t ∧ ∀ d, t * y d ≤ x d := by
  classical
  suffices ∀ S : Finset D, ∃ t : ℝ, 0 < t ∧ ∀ d ∈ S, t * y d ≤ x d by
    obtain ⟨t, ht, h⟩ := this Finset.univ
    exact ⟨t, ht, fun d => h d (Finset.mem_univ d)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a S _ ih =>
    obtain ⟨t, ht, h⟩ := ih
    by_cases ha : 0 < y a
    · let u := min t (x a / y a)
      have hu : 0 < u := lt_min ht (div_pos (hs a ha) ha)
      refine ⟨u, hu, ?_⟩
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact (le_div_iff₀ ha).mp (min_le_right _ _)
      by_cases hp : 0 < y d
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans (h d hd)
      exact (mul_nonpos_of_nonneg_of_nonpos hu.le (le_of_not_gt hp)).trans (hx d)
    refine ⟨t, ht, ?_⟩
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt ha)).trans (hx d)
    exact h d hd

/-- Smaller ranks are better. The transport argument does not need injectivity. -/
def Gain (r : O → ℕ) (x y : O → ℝ) : Prop :=
  ∃ o, x o < y o ∧ ∀ b, r b < r o → x b = y b

def Weak (r : O → ℕ) (x y : O → ℝ) := x = y ∨ Gain r x y
def blend (w : ℝ) (a b : O → ℝ) : O → ℝ := fun j => (1-w)*a j + w*b j

lemma gainSum {r : O → ℕ} (inj : Function.Injective r) {x y a b : O → ℝ} {w : ℝ}
    (hw : 0 < w) (hu : w < 1) (h : Weak r x y) (g : Weak r a b) :
    Weak r (blend w x a) (blend w y b) := by
  have u := sub_pos.mpr hu
  rcases h with rfl | ⟨i, hi, ei⟩ <;> rcases g with rfl | ⟨j, hj, ej⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨j, add_lt_add_right (mul_lt_mul_of_pos_left hj hw) _, ?_⟩
    intro k hk
    simp only [blend, ej k hk]
  · refine Or.inr ⟨i, add_lt_add_left (mul_lt_mul_of_pos_left hi u) _, ?_⟩
    intro k hk
    simp only [blend, ei k hk]
  · rcases lt_trichotomy (r i) (r j) with lt | eq | gt
    · refine Or.inr ⟨i, ?_, ?_⟩
      · simp only [blend, ej i lt]
        exact add_lt_add_left (mul_lt_mul_of_pos_left hi u) _
      intro k hk
      simp only [blend, ei k hk, ej k (hk.trans lt)]
    · have ij := inj eq
      subst j
      refine Or.inr ⟨i, add_lt_add (mul_lt_mul_of_pos_left hi u) (mul_lt_mul_of_pos_left hj hw), ?_⟩
      intro k hk
      simp only [blend, ei k hk, ej k hk]
    · refine Or.inr ⟨j, ?_, ?_⟩
      · simp only [blend, ei j gt]
        exact add_lt_add_right (mul_lt_mul_of_pos_left hj hw) _
      intro k hk
      simp only [blend, ej k hk, ei k (hk.trans gt)]

theorem lexMix {r : O → ℕ} (inj : Function.Injective r)
    {x y a b : O → ℝ} {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1)
    (h : Weak r x y) (g : Weak r a b) :
    Weak r (blend w x a) (blend w y b) := by
  rcases hw.eq_or_lt with e | h0
  · subst w
    unfold blend; simpa using h
  rcases hu.eq_or_lt with e | h1
  · subst w
    unfold blend; simpa using g
  exact gainSum inj h0 h1 h g

def jump (t : ℝ) (x y z : O → ℝ) := fun j => x j + t * (z j - y j)

lemma moveGain {r : O → ℕ} {t : ℝ} (ht : 0 < t) (x : O → ℝ)
    {y z : O → ℝ} (g : Gain r y z) : Gain r x (jump t x y z) := by
  obtain ⟨j, hj, e⟩ := g
  refine ⟨j, lt_add_of_pos_right _ (mul_pos ht (sub_pos.mpr hj)), ?_⟩
  intro b hb
  simp [jump, e b hb]

variable [Fintype I] [Fintype O]

def Feasible (x : I → O → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i, ∑ j, x i j = 1) ∧ (∀ j, ∑ i, x i j = 1)

def Efficient (r : I → O → ℕ) (x : I → O → ℝ) : Prop :=
  Feasible x ∧ ∀ z, Feasible z → (∀ i, Weak (r i) (x i) (z i)) →
    ¬ ∃ i, Gain (r i) (x i) (z i)

lemma total {t : ℝ} {x y z : D → ℝ} (hx : ∑ j, x j = 1)
    (hy : ∑ j, y j = 1) (hz : ∑ j, z j = 1) :
    ∑ j, (x j + t * (z j - y j)) = 1 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hx, hy, hz]
  ring

theorem supportTransfer {r : I → O → ℕ} {x y : I → O → ℝ}
    (hx : Efficient r x) (hy : Feasible y)
    (hs : ∀ i j, 0 < y i j → 0 < x i j) : Efficient r y := by
  obtain ⟨t, ht, bound⟩ := step (fun p : I × O => x p.1 p.2) (fun p => y p.1 p.2)
    (fun p => hx.1.1 _ _) (fun p => hs _ _)
  refine ⟨hy, ?_⟩
  intro z hz hw hg
  let u := fun i => jump t (x i) (y i) (z i)
  have hu : Feasible u := by
    refine ⟨?_, fun i => total (t := t) (hx.1.2.1 i) (hy.2.1 i) (hz.2.1 i),
      fun j => total (t := t) (hx.1.2.2 j) (hy.2.2 j) (hz.2.2 j)⟩
    intro i j
    have b : t * y i j ≤ x i j := bound (i,j)
    dsimp [u, jump]
    linarith [mul_nonneg ht.le (hz.1 i j)]
  apply hx.2 u hu
  · intro i
    rcases hw i with e | g
    · left
      funext j
      simp [u, jump, e]
    exact Or.inr (moveGain ht _ g)
  obtain ⟨i, gi⟩ := hg
  exact ⟨i, moveGain ht _ gi⟩

/-- At a changed top, the baseline weakly loses top mass. Either the
truth is strictly boosted, or a baseline strict loss survives. -/
theorem crossTop (p a q b w v : ℝ)
    (w0 : 0 ≤ w) (_w1 : w ≤ 1) (v0 : 0 ≤ v) (v1 : v ≤ 1)
    (boost : p ≤ a) (base : q ≤ p)
    (endpt : 0 < v → b < p)
    (gap : 0 < v ∨ q < p ∨ (0 < w ∧ p < a)) :
    (1-v)*q + v*b < (1-w)*p + w*a := by
  have lo := mul_nonneg w0 (sub_nonneg.mpr boost)
  rcases v0.eq_or_lt with e | h
  · subst v
    rcases gap with bad | g | ⟨hw, ha⟩
    · exact (lt_irrefl _ bad).elim
    · nlinarith
    · nlinarith [mul_pos hw (sub_pos.mpr ha)]
  nlinarith [mul_pos h (sub_pos.mpr (endpt h)),
    mul_nonneg (sub_nonneg.mpr v1) (sub_nonneg.mpr base)]

/-- Unclaimed consumption at time t after the collision. -/
theorem lastBound {n t s c : ℝ} (h : t < 1)
    (single : (n-2)*t ≤ s) (all : 1+s+c = n*t) : c < 1 := by
  linarith

theorem separation {w : ℝ} (hw : 0 < w) :
    (1-w)*(2/3 : ℝ) + w*1 > 2/3 := by linarith

lemma blendFeasible {x y : I → O → ℝ} (h : Feasible x) (g : Feasible y)
    {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) :
    Feasible (fun i => blend w (x i) (y i)) := by
  refine ⟨fun i j => add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (h.1 i j))
      (mul_nonneg hw (g.1 i j)), ?_, ?_⟩
  · intro i
    simp only [blend, Finset.sum_add_distrib, ← Finset.mul_sum, h.2.1 i, g.2.1 i]
    ring
  intro j
  simp only [blend, Finset.sum_add_distrib, ← Finset.mul_sum, h.2.2 j, g.2.2 j]
  ring

/- The profile argument P can include labels. Deviations are directed:
the first argument contains the agent's true rank. -/
variable {P : Type}
def Fair (r : I → O → ℕ) (x : I → O → ℝ) :=
  ∀ i k, Weak (r i) (x k) (x i)

def Truth (r : P → I → O → ℕ) (dev : P → P → I → Prop)
    (x : P → I → O → ℝ) :=
  ∀ p q i, dev p q i → Weak (r p i) (x q i) (x p i)

theorem glue (r : P → I → O → ℕ) (inj : ∀ p i, Function.Injective (r p i))
    (dev : P → P → I → Prop) (top : P → I → O)
    (best : ∀ p i j, r p i (top p i) ≤ r p i j)
    (x b : P → I → O → ℝ) (w : P → ℝ) (range : ∀ p, 0 ≤ w p ∧ w p ≤ 1)
    (eff : ∀ p, Efficient (r p) (x p)) (fair : ∀ p, Fair (r p) (x p))
    (sp : Truth r dev x)
    (feas : ∀ p, Feasible (b p)) (fairB : ∀ p, Fair (r p) (b p))
    (supp : ∀ p i j, 0 < b p i j → 0 < x p i j)
    (same : ∀ p q i, dev p q i → top p i = top q i →
      w p = w q ∧ Weak (r p i) (b q i) (b p i))
    (boost : ∀ p i, x p i (top p i) ≤ b p i (top p i))
    (enter : ∀ p q i, dev p q i → top p i ≠ top q i → 0 < w q →
      b q i (top p i) < x p i (top p i))
    (exitGap : ∀ p q i, dev p q i → top p i ≠ top q i → 0 < w p →
      x q i (top p i) < x p i (top p i) ∨ x p i (top p i) < b p i (top p i)) :
    let m := fun p i => blend (w p) (x p i) (b p i)
    (∀ p, Efficient (r p) (m p)) ∧ (∀ p, Fair (r p) (m p)) ∧ Truth r dev m := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro p
    apply supportTransfer (eff p)
      (blendFeasible (eff p).1 (feas p) (range p).1 (range p).2)
    intro i j hj
    by_contra! h
    have hb := le_of_not_gt (mt (supp p i j) (not_lt_of_ge h))
    exact (not_lt_of_ge (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (range p).2) h)
      (mul_nonpos_of_nonneg_of_nonpos (range p).1 hb))) hj
  · intro p i k
    exact lexMix (inj p i) (range p).1 (range p).2 (fair p i k) (fairB p i k)
  intro p q i d
  dsimp only
  have orig := sp p q i d
  by_cases eq : top p i = top q i
  · obtain ⟨e, hw⟩ := same p q i d eq
    rw [← e]
    exact lexMix (inj p i) (range p).1 (range p).2 orig hw
  have base : x q i (top p i) ≤ x p i (top p i) := by
    rcases orig with e | ⟨j, hj, hj'⟩
    · rw [e]
    rcases (best p i j).eq_or_lt with e | h
    · rw [inj p i e]
      exact hj.le
    exact (hj' _ h).le
  by_cases inactive : w p = 0 ∧ w q = 0
  · unfold blend
    simpa [inactive.1, inactive.2] using orig
  refine Or.inr ⟨top p i, ?_, fun j hj => (not_lt_of_ge (best p i j) hj).elim⟩
  apply crossTop _ _ _ _ _ _ (range p).1 (range p).2 (range q).1 (range q).2
    (boost p i) base (enter p q i d eq)
  rcases (range q).1.eq_or_lt with e | h
  · have wp := lt_of_le_of_ne (range p).1 (fun ep => inactive ⟨ep.symm, e.symm⟩)
    exact Or.inr ((exitGap p q i d eq wp).imp_right fun g => ⟨wp,g⟩)
  exact Or.inl h

#print axioms glue
#print axioms step
#print axioms lexMix
#print axioms moveGain
#print axioms supportTransfer
#print axioms crossTop
#print axioms lastBound
#print axioms separation
end
end SerialFaces
