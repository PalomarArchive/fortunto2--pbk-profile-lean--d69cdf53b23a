/- Copyright 2026 Rustam Salavatov
SPDX-License-Identifier: Apache-2.0
-/
module

public import H1.Overlap

@[expose] public section
namespace H1
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {T : ℕ} [NeZero T]
  {D g : I → ℕ} [∀ i, NeZero (D i)] [∀ i, NeZero (g i)] (hD : ∀ i, D i ∣ T)
  (hd : ∀ i, g i ∣ D i)

def mask (u : I) (d : ℕ) (i : I) : Set (ZMod (D i)) :=
  {x | i = u ∧ d ∣ x.val}

def Stable (base : I) (F : Set (∀ i, Set (ZMod (D i)))) :=
  ∀ E ∈ F, ∀ t : ∀ i, ZMod (D i), t base = 0 →
    cond (obs hd) (count hD E) t = count hD E t

theorem stable_of_dvd (base : I) (hb : g base = D base)
    (h : ∀ u, u ≠ base → G D u ∣ g u) (F) : Stable hD hd base F := by
  have allG (u) : G D u ∣ g u := by
    by_cases e : u = base
    · subst u
      rw [hb]
      exact Nat.gcd_dvd_left _ _
    exact h u e
  exact fun E _ t _ => congrFun (overlap hD hd allG E) t

omit [Fintype I] [DecidableEq I] [NeZero T] in
theorem mask_test (u : I) {d : ℕ} (h : d ∣ D u) (t : ∀ i, ZMod (D i)) (r : ZMod T) :
    (∀ i, red (hD i) r - t i ∉ mask (D := D) u d i) ↔
      red h (red (hD u) r - t u) ≠ 0 := by
  have aux (x : ZMod (D u)) : d ∣ x.val ↔ red h x = 0 := by
    rw [← Nat.modEq_zero_iff_dvd,← ZMod.natCast_eq_natCast_iff, Nat.cast_zero,
      ← map_natCast (red h),ZMod.natCast_zmod_val]
  simp [mask,aux]

omit [∀ i, NeZero (g i)] in
theorem pair_needed {F : Set (∀ i, Set (ZMod (D i)))} {base : I} (hs : Stable hD hd base F)
    (u i : I) (hu : u ≠ base) (hi : i ≠ u) {d e : ℕ} (ha : d ∣ D u) (hb : e ∣ D i)
    (hA : mask u d ∈ F) (hB : mask i e ∈ F)
    (hAB : (fun j => mask u d j ∪ mask i e j) ∈ F) : Nat.gcd d e ∣ g u := by
  classical
  let A := mask (D := D) u d
  let C := mask (D := D) i e
  let t : ∀ j, ZMod (D j) := fun j => if j = u then ↑(g u) else 0
  have eq : obs hd t = obs hd 0 := by
    funext j
    by_cases hj : j = u
    · subst j
      simp only [obs,t,ite_true,map_natCast,Pi.zero_apply,map_zero,ZMod.natCast_self]
    · simp only [obs,t,ite_eq_right hj,Pi.zero_apply]
  have same (E) (he : E ∈ F) : count hD E t = count hD E 0 := by
    rw [← hs E he t (by simp [t,Ne.symm hu]), ← hs E he 0 rfl]
    simp only [cond,cell,eq]
  let both (s : ∀ j, ZMod (D j)) (r : ZMod T) : ℝ :=
    if red ha (red (hD u) r - s u) = 0 ∧ red hb (red (hD i) r - s i) = 0 then 1 else 0
  have inclusion (s) : ∑ r, both s r = (∑ _ : ZMod T, (1 : ℝ)) - count hD A s -
      count hD C s + count hD (fun j => A j ∪ C j) s := by
    unfold count
    rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    simp only [A,C,Set.mem_union,not_or,forall_and,mask_test hD u ha,mask_test hD i hb,both]
    split_ifs <;> first | norm_num; done | grind
  have heq : ∑ r, both t r = ∑ r, both 0 r := by
    rw [inclusion,inclusion,same A hA,same C hB,same _ hAB]
  have pos : 0 < ∑ r, both t r := by
    rw [heq]
    exact sum_pos' (fun r _ => by unfold both; split <;> norm_num)
      ⟨0,mem_univ _,by simp [both]⟩
  have ex : ∃ r, 0 < both t r := by
    by_contra! hn
    exact pos.not_ge (sum_nonpos fun r _ => hn r)
  obtain ⟨r,hr⟩ := ex
  unfold both at hr
  split at hr
  · rename_i h
    obtain ⟨h1,h2⟩ := h
    simp only [t,ite_true,ite_eq_right hi,map_sub,map_natCast,sub_zero,sub_eq_zero] at h1 h2
    let a := Nat.gcd_dvd_left d e
    let b := Nat.gcd_dvd_right d e
    have E : ((red a).comp (red ha)).comp (red (hD u)) =
        ((red b).comp (red hb)).comp (red (hD i)) := RingHom.ext_zmod _ _
    have v := DFunLike.congr_fun E r
    simp only [RingHom.comp_apply,h1,h2,map_zero,map_natCast] at v
    exact Nat.modEq_zero_iff_dvd.mp ((ZMod.natCast_eq_natCast_iff _ 0 _).mp (by simpa using v))
  · simp at hr

theorem arbitrary_iff (base : I) (hb : g base = D base) :
    Stable hD hd base Set.univ ↔ ∀ u, u ≠ base → G D u ∣ g u := by
  constructor
  · intro hs u hu
    apply (G_test D (fun i => NeZero.ne _) u (NeZero.ne _)).mpr
    exact fun i hi => pair_needed hD hd hs u i hu hi (dvd_refl _) (dvd_refl _) trivial trivial trivial
  · exact fun h => stable_of_dvd hD hd base hb h _

end
end H1
