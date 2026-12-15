/- Copyright 2026 Rustam Salavatov
SPDX-License-Identifier: Apache-2.0
Adapted from fortunto2/romanoff-profile-lean at 6e2dc14d5293a89937a07edcdb4d43b9bf9073e2.
ProfileJensen cap concavity generalized to arbitrary real cap and slope.
-/
module

public import H1.Law

@[expose] public section
namespace H1
open Finset
noncomputable section

theorem cap_concave (c k t : ℝ) : ConcaveOn ℝ (Set.Icc 0 t) (cap c k) := by
  refine ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [cap, smul_eq_mul]
  apply le_min
  · nlinarith [mul_le_mul_of_nonneg_left (min_le_left c (k*x)) ha,
      mul_le_mul_of_nonneg_left (min_le_left c (k*y)) hb,congrArg (· * c) hab]
  · nlinarith [mul_le_mul_of_nonneg_left (min_le_right c (k*x)) ha,
      mul_le_mul_of_nonneg_left (min_le_right c (k*y)) hb]

theorem eight {d g : ℕ} [NeZero d] (hd : g ∣ d) (hg : g ∣ 4) (eg : g = 4)
    (h8 : 8 ∣ d) (s : ZMod 4) (j : ℕ) :
    survivalFactor hd hg (fib h8 0) s (red hd (j : ZMod d)) =
      if s = j then 1/2 else 1 := by
  subst g
  have H (x) (hx : x ∈ fib h8 0) : red hd x = 0 := by
    have e : red hd = (red (show 4 ∣ 8 by decide)).comp (red h8) := RingHom.ext_zmod _ _
    rw [e,RingHom.comp_apply,(mem_filter.mp hx).2,map_zero]
  have er : red hg s = s := DFunLike.congr_fun
    (show red hg = RingHom.id _ from RingHom.ext_zmod _ _) s
  unfold survivalFactor
  rw [er,map_natCast]
  have eq : ({x ∈ fib h8 0 | red hd x = s - (j : ZMod 4)} : Finset _) =
      if s = j then fib h8 0 else ∅ := by
    ext x
    rw [mem_filter]
    by_cases hx : x ∈ fib h8 0
    · rw [H x hx,eq_comm (a := (0 : ZMod 4)),sub_eq_zero]
      split <;> simp_all only [and_true,and_false,notMem_empty,iff_self]
    · split <;> simp [hx]
  rw [eq]
  split
  · rw [card_fiber_red h8]
    have hp : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    have e : ((d/8 : ℕ) : ℝ) * 8 = d := by exact_mod_cast Nat.div_mul_cancel h8
    push_cast
    field_simp
    linarith
  · simp

variable {n T : ℕ} {D g h : Fin n → ℕ} [NeZero T] [∀ u, NeZero (D u)]
  [∀ u, NeZero (g u)] (hD : ∀ u, D u ∣ T)
  (hd : ∀ u, g u ∣ D u)

omit [NeZero T] in
/-- The retained shift gives a conditional mean of half the survivors on a match
and all on a mismatch. A cap between these levels gives strict gain. -/
theorem row_strict (hm : 4 ∣ T) (hg : ∀ u, g u ∣ 4)
    (R : Finset (ZMod T)) (E : ∀ u, Finset (ZMod (D u)))
    (u : Fin n) (eg : g u = 4) (h8 : 8 ∣ D u)
    (he : E u = fib h8 0) (inactive : ∀ i, i ≠ u → E i = ∅)
    (s : ZMod 4) (hr : ∀ r ∈ R, red hm r = s)
    (c k : ℝ) (lo : k * (#R / 2 : ℝ) < c) (hi : c < k * #R) :
    B hD R E hd (cap c k) < B hD R E (g := fun _ => 1) (fun _ => one_dvd _) (cap c k) := by
  let t (j : ℕ) : ∀ i, ZMod (D i) := fun _ => j
  have mean (j : ℕ) : Y hD R E hd (t j) = #R * (if s = j then 1/2 else 1 : ℝ) := by
    rw [exact_profile hD R E hm hd hg,← sum_by_class hm R
      (fun a => ∏ i, survivalFactor (hd i) (hg i) (E i) a (cls hd (t j) i))]
    have eq (r) (h : r ∈ R) :
        (∏ i, survivalFactor (hd i) (hg i) (E i) (red hm r) (cls hd (t j) i)) =
          (if s = j then 1/2 else 1 : ℝ) := by
      rw [hr r h,prod_eq_single u,he]
      · exact eight _ _ eg h8 s j
      · intro i _ hn
        simp [inactive i hn,survivalFactor]
      · simp
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  apply (strict_iff hD R E hd (h := fun _ => 1) _ (fun _ => one_dvd _) c k).mpr
  refine ⟨t s.val,t (s+1).val,Subsingleton.elim _ _,?_,?_⟩
  · rw [mean,ZMod.natCast_zmod_val,ite_eq_left rfl]
    simpa [div_eq_mul_inv] using lo
  · rw [mean,ZMod.natCast_zmod_val,ite_eq_right (by simp; decide),mul_one]
    exact hi

theorem finite_strict {A : Type} [Fintype A] [Nonempty A] [∀ i, NeZero (h i)]
    (he : ∀ i, h i ∣ D i) (hh : ∀ i, h i ∣ g i)
    (R : A → Finset (ZMod T)) (E : A → ∀ i, Finset (ZMod (D i))) (c k : ℝ) :
    (expectation fun a => B hD (R a) (E a) hd (cap c k)) <
      (expectation fun a => B hD (R a) (E a) he (cap c k)) ↔
    ∃ a x y, cls he x = cls he y ∧ k * Y hD (R a) (E a) hd x < c ∧
      c < k * Y hD (R a) (E a) hd y := by
  unfold expectation avg
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  have iff' (a) := strict_iff hD (R a) (E a) hd he hh c k
  simp_rw [← iff']
  constructor
  · intro ht
    by_contra! hn
    exact ht.not_ge (sum_le_sum fun a _ => hn a)
  · rintro ⟨a,ha⟩
    exact sum_lt_sum (fun i _ => (chain hD (R i) (E i) hd he hh _ (cap_concave c k _)).2.1)
      ⟨a,mem_univ _,ha⟩
end
end H1
