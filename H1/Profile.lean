/- Copyright 2026 Rustam Salavatov
SPDX-License-Identifier: Apache-2.0
Adapted from fortunto2/romanoff-profile-lean at 6e2dc14d5293a89937a07edcdb4d43b9bf9073e2.
Defs and ExactProfile generalized to arbitrary profile and unit divisors.
-/
module

public import Mathlib

@[expose] public section

namespace H1
open Finset
noncomputable section
abbrev red {T D : ℕ} (h : D ∣ T) : ZMod T →+* ZMod D := ZMod.castHom h (ZMod D)

/-- Number of base survivors `r ∈ R` that survive every unit, for unit shifts `t`:
unit `u` kills `r` when `(r mod D u) - t u ∈ E u`. -/
def survivors {T n : ℕ} (D : Fin n → ℕ) (hD : ∀ u, D u ∣ T) (R : Finset (ZMod T))
    (E : ∀ u, Finset (ZMod (D u))) (t : ∀ u, ZMod (D u)) : ℕ :=
  #{r ∈ R | ∀ u, red (hD u) r - t u ∉ E u}

/-- Exact average of `φ (survivors)` over all unit shifts, uniform on `∏ u, ℤ/(D u)`. -/
noncomputable def exactAvg {T n : ℕ} (D : Fin n → ℕ) [∀ u, NeZero (D u)] (hD : ∀ u, D u ∣ T)
    (R : Finset (ZMod T)) (E : ∀ u, Finset (ZMod (D u))) (φ : ℝ → ℝ) : ℝ :=
  (∑ t : (∀ u, ZMod (D u)), φ (survivors D hD R E t)) / ∏ u, (D u : ℝ)

/-- The plain Jensen bound: every unit replaced by its mean survival factor `1 - |E u| / D u`. -/
noncomputable def jensenBound {T n : ℕ} (D : Fin n → ℕ) (R : Finset (ZMod T))
    (E : ∀ u, Finset (ZMod (D u))) (φ : ℝ → ℝ) : ℝ :=
  φ (#R * ∏ u, (1 - (#(E u) : ℝ) / D u))


/-- All fibres of the reduction `ZMod D → ZMod g` have the same size. -/
theorem card_fiber_eq {D g : ℕ} [NeZero D] (h : g ∣ D) (c c' : ZMod g) :
    #{x : ZMod D | red h x = c} = #{x : ZMod D | red h x = c'} := by
  obtain ⟨a, ha⟩ := ZMod.ringHom_surjective (red h) (c' - c)
  refine Finset.card_bij (fun x _ => x + a) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [map_add, ha, hx]; ring
  · intro x _ y _ hxy
    exact add_right_cancel hxy
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨y - a, ?_, by ring⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [map_sub, ha, hy]; ring

/-- Every fibre of the reduction `ZMod D → ZMod g` has `D / g` elements. -/
theorem card_fiber_red {D g : ℕ} [NeZero D] [NeZero g] (h : g ∣ D) (c : ZMod g) :
    #{x : ZMod D | red h x = c} = D / g := by
  have h1 : #(univ : Finset (ZMod D)) = ∑ b : ZMod g, #{x : ZMod D | red h x = b} :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have h2 : ∑ b : ZMod g, #{x : ZMod D | red h x = b} = g * #{x : ZMod D | red h x = c} := by
    calc ∑ b : ZMod g, #{x : ZMod D | red h x = b}
        = ∑ _b : ZMod g, #{x : ZMod D | red h x = c} :=
          Finset.sum_congr rfl fun b _ => card_fiber_eq h b c
      _ = g * #{x : ZMod D | red h x = c} := by simp [ZMod.card]
  rw [Finset.card_univ, ZMod.card] at h1
  have h3 : D = g * #{x : ZMod D | red h x = c} := h1.trans h2
  calc #{x : ZMod D | red h x = c}
      = g * #{x : ZMod D | red h x = c} / g :=
        (Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne g))).symm
    _ = D / g := by rw [← h3]

def profile {T m : ℕ} (hm : m ∣ T) (R : Finset (ZMod T)) (s : ZMod m) : ℕ :=
  #{r ∈ R | red hm r = s}


def survivalFactor {D g m : ℕ} (hd : g ∣ D) (hm : g ∣ m)
    (E : Finset (ZMod D)) (s : ZMod m) (c : ZMod g) : ℝ :=
  1 - (g : ℝ) / D * #{x ∈ E | red hd x = red hm s - c}

abbrev fib {D g : ℕ} [NeZero D] (hd : g ∣ D) (c : ZMod g) :=
  ({x | red hd x = c} : Finset (ZMod D))

def cls {n : ℕ} {D g : Fin n → ℕ} (hd : ∀ u, g u ∣ D u)
    (t : ∀ u, ZMod (D u)) := fun u => red (hd u) (t u)

theorem red_comp {T D g m : ℕ} (hd : g ∣ D) (hg : g ∣ m)
    (hm : m ∣ T) (hD : D ∣ T) (r : ZMod T) :
    red hd (red hD r) = red hg (red hm r) := by
  have : (red hd).comp (red hD) = (red hg).comp (red hm) := RingHom.ext_zmod _ _
  exact DFunLike.congr_fun this r

theorem unit_factor {D g m : ℕ} [NeZero g] (hd : g ∣ D) (hm : g ∣ m) [NeZero D] (E : Finset (ZMod D)) (r' : ZMod D) (s : ZMod m)
    (hr : red hd r' = red hm s)
    (c : ZMod (g)) :
    ∑ x ∈ fib hd c, (if r' - x ∉ E then (1 : ℝ) else 0) =
      ((D / g : ℕ) : ℝ) * survivalFactor hd hm E s c := by
  have hcard : #(fib hd c) = D / g := card_fiber_red hd c
  have hdiv : D = g * (D / g) :=
    (Nat.mul_div_cancel' hd).symm
  have hN : (0 : ℝ) < ((D / g : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne D)) hd)
      (Nat.pos_of_ne_zero (NeZero.ne _))
  have hg : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hD' : (D : ℝ) = (g : ℝ) * ((D / g : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  have hsplit : ∀ x : ZMod D,
      (if r' - x ∉ E then (1 : ℝ) else 0) = 1 - if r' - x ∈ E then 1 else 0 := by
    intro x; by_cases h : r' - x ∈ E <;> simp [h]
  have hbij : #{x ∈ fib hd c | r' - x ∈ E} =
      #{x ∈ E | red hd x = red hm s - c} := by
    refine Finset.card_bij (fun x _ => r' - x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨hx.2, ?_⟩
      rw [map_sub, hr, hx.1]
    · intro x _ y _ hxy
      exact sub_right_inj.mp hxy
    · intro y hy
      simp only [Finset.mem_filter] at hy
      refine ⟨r' - y, ?_, by ring⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, by simpa using hy.1⟩
      rw [map_sub, hr, hy.2]; ring
  simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_boole, nsmul_eq_mul,
    mul_one]
  rw [hcard, hbij]
  unfold survivalFactor
  rw [hD']
  have e : (g : ℝ) / ((g : ℝ) * ((D / g : ℕ) : ℝ)) =
      1 / ((D / g : ℕ) : ℝ) := by
    field_simp
  rw [e, mul_sub, mul_one, ← mul_assoc, mul_one_div_cancel hN.ne', one_mul]

theorem survivors_eq_sum {T n : ℕ} (D : Fin n → ℕ) (hD : ∀ u, D u ∣ T) (R : Finset (ZMod T))
    (E : ∀ u, Finset (ZMod (D u))) (t : ∀ u, ZMod (D u)) :
    (survivors D hD R E t : ℝ) =
      ∑ r ∈ R, ∏ u, (if red (hD u) r - t u ∉ E u then (1 : ℝ) else 0) := by
  unfold survivors
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with h
  · exact (Finset.prod_eq_one fun u _ => ite_eq_left (h u)).symm
  · obtain ⟨u, hu⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)).symm

theorem sum_by_class {T m : ℕ} [NeZero m] (hm : m ∣ T) (R : Finset (ZMod T)) (G : ZMod m → ℝ) :
    ∑ r ∈ R, G (red hm r) = ∑ s : ZMod m, (profile hm R s : ℝ) * G s := by
  rw [← Finset.sum_fiberwise R (red hm) (fun r => G (red hm r))]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : ∀ r ∈ ({r ∈ R | red hm r = s} : Finset (ZMod T)), G (red hm r) = G s :=
    fun r hr => by rw [(Finset.mem_filter.mp hr).2]
  rw [Finset.sum_congr rfl this]
  simp [profile]

theorem cls_fiber {n : ℕ} {D g : Fin n → ℕ} (hd : ∀ u, g u ∣ D u) [∀ u, NeZero (D u)] (c : ∀ u, ZMod (g u)) :
    ({t | cls hd t = c} : Finset (∀ u, ZMod (D u))) = Fintype.piFinset (fun u => fib (hd u) (c u)) := by
  ext t
  simp [cls, Fintype.mem_piFinset, funext_iff]

theorem fiber_sum {T n m : ℕ} [NeZero m] (hm : m ∣ T) {D g : Fin n → ℕ} (hd : ∀ u, g u ∣ D u) [∀ u, NeZero (D u)]
    [∀ u, NeZero (g u)] (hg : ∀ u, g u ∣ m)
    (hD : ∀ u, D u ∣ T) (R : Finset (ZMod T)) (E : ∀ u, Finset (ZMod (D u)))
    (c : ∀ u, ZMod (g u)) :
    ∑ t ∈ ({t | cls hd t = c} : Finset (∀ u, ZMod (D u))), (survivors D hD R E t : ℝ) =
      (∏ u, ((D u / g u : ℕ) : ℝ)) *
        ∑ s : ZMod m, (profile hm R s : ℝ) * ∏ u, survivalFactor (hd u) (hg u) (E u) s (c u) := by
  have h1 : ∀ r ∈ R,
      ∑ t ∈ Fintype.piFinset (fun u => fib (hd u) (c u)),
          ∏ u, (if red (hD u) r - t u ∉ E u then (1 : ℝ) else 0) =
        (∏ u, ((D u / g u : ℕ) : ℝ)) *
          ∏ u, survivalFactor (hd u) (hg u) (E u) (red hm r) (c u) := by
    intro r _
    calc ∑ t ∈ Fintype.piFinset (fun u => fib (hd u) (c u)),
          ∏ u, (if red (hD u) r - t u ∉ E u then (1 : ℝ) else 0)
        = ∏ u, ∑ x ∈ fib (hd u) (c u), (if red (hD u) r - x ∉ E u then (1 : ℝ) else 0) :=
          (Finset.prod_univ_sum (fun u => fib (hd u) (c u))
            (fun u x => if red (hD u) r - x ∉ E u then (1 : ℝ) else 0)).symm
      _ = ∏ u, (((D u / g u : ℕ) : ℝ) *
            survivalFactor (hd u) (hg u) (E u) (red hm r) (c u)) :=
          Finset.prod_congr rfl fun u _ =>
            unit_factor (hd u) (hg u) (E u) (red (hD u) r) (red hm r) (red_comp (hd u) (hg u) hm (hD u) r) (c u)
      _ = _ := Finset.prod_mul_distrib
  rw [cls_fiber]
  simp_rw [survivors_eq_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  exact sum_by_class hm R (fun s => ∏ u, survivalFactor (hd u) (hg u) (E u) s (c u))

end
end H1
