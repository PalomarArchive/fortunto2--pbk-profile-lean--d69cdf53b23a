/- Copyright 2026 Rustam Salavatov
SPDX-License-Identifier: Apache-2.0
Adapted from fortunto2/romanoff-profile-lean at 6e2dc14d5293a89937a07edcdb4d43b9bf9073e2.
ExactProfile fiber Jensen argument separated into total and jensen for finite maps.
-/
module

public import Mathlib

@[expose] public section
namespace H1
open Finset
noncomputable section
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]

def cell (p : A → B) (a : A) := ({x | p x = p a} : Finset A)
def avg (s : Finset A) (X : A → ℝ) := (∑ x ∈ s, X x) / #s
def cond (p : A → B) (X : A → ℝ) (a : A) := avg (cell p a) X

omit [Fintype B] in
theorem self_mem (p : A → B) (a : A) : a ∈ cell p a := by simp [cell]

theorem total (p : A → B) (X : A → ℝ) (s : Finset A)
    (hs : ∀ a ∈ s, ∀ x, p x = p a → x ∈ s) :
    ∑ x ∈ s, cond p X x = ∑ x ∈ s, X x := by
  rw [← sum_fiberwise s p (cond p X), ← sum_fiberwise s p X]
  refine sum_congr rfl fun b _ => ?_
  let t := s.filter (fun x => p x = b)
  by_cases ht : t.Nonempty
  · have e : ∀ x ∈ t, cond p X x = avg t X := by
      intro x hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      have h : cell p x = t := by
        ext y
        simp only [cell,t,mem_filter,mem_univ,true_and,h2]
        exact ⟨fun hy => ⟨hs x h1 y (hy.trans h2.symm),hy⟩,And.right⟩
      rw [cond,h]
    change ∑ x ∈ t, cond p X x = ∑ x ∈ t, X x
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul, avg, mul_div_cancel₀]
    exact Nat.cast_ne_zero.mpr (card_pos.mpr ht).ne'
  · change ∑ x ∈ t, cond p X x = ∑ x ∈ t, X x
    simp [not_nonempty_iff_eq_empty.mp ht]

omit [Fintype C] in
theorem tower (p : A → B) (q : A → C) (refines : ∀ x y, p x = p y → q x = q y)
    (X : A → ℝ) : cond q (cond p X) = cond q X := by
  funext a
  unfold cond avg
  congr 1
  apply total p X
  intro y hy x h
  simp only [cell,mem_filter,mem_univ,true_and] at *
  exact (refines x y h).trans hy

omit [Fintype A] in
theorem avg_mem {S : Set ℝ} (hc : Convex ℝ S) (s : Finset A) (hs : s.Nonempty)
    (X : A → ℝ) (hX : ∀ x, X x ∈ S) : avg s X ∈ S := by
  have hp : (0 : ℝ) < #s := by exact_mod_cast card_pos.mpr hs
  have e := hc.sum_mem (t := s) (w := fun _ => (1 : ℝ) / #s) (z := X)
    (fun _ _ => by positivity) (by simp [hp.ne']) (fun x _ => hX x)
  simpa [smul_eq_mul, mul_sum,sum_mul,avg,div_eq_mul_inv,mul_comm] using e

theorem jensen {S : Set ℝ} (p : A → B) (X f : A → ℝ) (φ : ℝ → ℝ)
    (hφ : ConcaveOn ℝ S φ) (hX : ∀ x, X x ∈ S) (hf : f = cond p X) :
    ∑ x, φ (X x) ≤ ∑ x, φ (f x) := by
  subst f
  rw [← total p (fun x => φ (X x)) univ (by simp)]
  refine sum_le_sum fun a _ => ?_
  have hp : (0 : ℝ) < #(cell p a) := by exact_mod_cast card_pos.mpr ⟨a,self_mem p a⟩
  have e := hφ.le_map_sum (t := cell p a) (w := fun _ => (1 : ℝ) / #(cell p a))
    (p := X) (fun _ _ => by positivity) (by simp [hp.ne']) (fun x _ => hX x)
  simpa [smul_eq_mul, mul_sum,sum_mul,cond,avg,div_eq_mul_inv,mul_comm] using e

theorem compare {S : Set ℝ} (p : A → B) (q : A → C)
    (refines : ∀ x y, p x = p y → q x = q y) (X : A → ℝ)
    (φ : ℝ → ℝ) (hφ : ConcaveOn ℝ S φ) (hX : ∀ x, X x ∈ S) :
    ∑ x, φ (cond p X x) ≤ ∑ x, φ (cond q X x) :=
  jensen q _ _ φ hφ (fun x => avg_mem hφ.1 _ ⟨x,self_mem p x⟩ X hX)
    (tower p q refines X).symm

def cap (c k x : ℝ) := min c (k*x)

omit [Fintype A] in
theorem strict_cell (s : Finset A) (hs : s.Nonempty) (X : A → ℝ) (c k : ℝ) :
    avg s (cap c k ∘ X) < cap c k (avg s X) ↔
      (∃ x ∈ s, k * X x < c) ∧ (∃ y ∈ s, c < k * X y) := by
  have hp : (0 : ℝ) < #s := by exact_mod_cast card_pos.mpr hs
  have aux (F G : A → ℝ) (h : ∀ i, F i ≤ G i) :
      ∑ i ∈ s, F i < ∑ i ∈ s, G i ↔ ∃ i ∈ s, F i < G i := by
    refine ⟨fun hh => ?_,sum_lt_sum (fun i _ => h i)⟩
    by_contra! hn
    exact hh.not_ge (sum_le_sum hn)
  unfold avg cap
  rw [lt_min_iff, div_lt_iff₀ hp, ← mul_div_assoc, div_lt_div_iff_of_pos_right hp,
    mul_comm c, ← nsmul_eq_mul, ← sum_const, mul_sum]
  simp only [Function.comp_apply]
  rw [aux (fun i => min c (k*X i)) (fun _ => c) (fun _ => min_le_left _ _),
    aux (fun i => min c (k*X i)) (fun i => k*X i) (fun _ => min_le_right _ _)]
  simp [min_lt_iff]

theorem strict (p : A → B) (q : A → C) (refines : ∀ x y, p x = p y → q x = q y)
    (X : A → ℝ) (c k : ℝ) :
    (∑ x, cap c k (cond p X x)) < ∑ x, cap c k (cond q X x) ↔
      ∃ x y, q x = q y ∧ k * cond p X x < c ∧ c < k * cond p X y := by
  let Y := cond p X
  change (∑ x, (cap c k ∘ Y) x) < _ ↔ _
  rw [← total q (cap c k ∘ Y) univ (by simp), ← tower p q refines X]
  have le (a : A) : cond q (cap c k ∘ Y) a ≤ cap c k (cond q Y a) := by
    have hp : (0 : ℝ) < #(cell q a) := by exact_mod_cast card_pos.mpr ⟨a,self_mem q a⟩
    unfold cond avg cap
    refine le_min ((div_le_iff₀ hp).mpr ?_) ?_
    · simpa [mul_comm] using sum_le_sum (s := cell q a)
        (f := fun i => min c (k * Y i)) (g := fun _ => c) (fun i _ => min_le_left _ _)
    · rw [← mul_div_assoc,mul_sum]
      exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => min_le_right _ _) hp.le
  constructor
  · intro h
    by_contra! hn
    apply h.not_ge
    refine sum_le_sum fun a _ => le_of_not_gt fun ha => ?_
    obtain ⟨⟨x,hx,h1⟩,y,hy,h2⟩ := (strict_cell _ ⟨a,self_mem q a⟩ Y c k).mp ha
    exact h2.not_ge (hn x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h1)
  · rintro ⟨x,y,e,hx,hy⟩
    exact sum_lt_sum (fun a _ => le a) ⟨x,mem_univ _,(strict_cell _ ⟨x,self_mem q x⟩ Y c k).mpr
      ⟨⟨x,self_mem q x,hx⟩,y,by simp [cell,e],hy⟩⟩
end
end H1
