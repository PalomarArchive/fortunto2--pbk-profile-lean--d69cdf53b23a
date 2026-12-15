/- Copyright 2026 Rustam Salavatov
SPDX-License-Identifier: Apache-2.0
-/
module

public import H1.Strict
public import H1.Witnesses

@[expose] public section
namespace H1
open Finset

theorem primeTest_sound {p : ℕ} (h : primeTest p = true) : p.Prime := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, fun d hd hdp => ?_⟩
  have test := h.2 d (List.mem_range.mpr (Nat.lt_succ_of_le hdp))
  simpa [Nat.not_lt.mpr hd, Nat.dvd_iff_mod_eq_zero] using test

theorem excluded_eight {b q d : ℕ} [NeZero d] (h8 : 8 ∣ d)
    (hq : q.Prime) (ho : orderOf (b : ZMod q) = 8) :
    excluded b d (1 : ZMod q) = fib h8 0 := by
  let : Fact q.Prime := ⟨hq⟩
  ext r
  have e : red h8 r = (r.val : ZMod 8) := by
    calc
      _ = red h8 (r.val : ZMod d) := by rw [ZMod.natCast_zmod_val]
      _ = _ := map_natCast _ _
  simp only [excluded, fib, mem_filter, mem_univ, true_and, isUnit_iff_ne_zero,
    not_not, sub_eq_zero, e, ZMod.natCast_eq_zero_iff]
  rw [eq_comm, ← orderOf_dvd_iff_pow_eq_one, ho]

theorem witness_order {b q l lo : ℕ} {hits : List (ℕ × ℕ)} {rs : List ℕ}
    (hw : witness b q l hits rs lo = true) : orderOf (b : ZMod q) = 8 := by
  simp only [witness, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
  have hq : q.Prime := primeTest_sound (by tauto)
  have h8 : b^8 % q = 1 := by tauto
  have hn : (List.range 7).all (fun i => b^(i+1) % q != 1) = true := by tauto
  have test (m : ℕ) : (b : ZMod q)^m = 1 ↔ b^m % q = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod q), ZMod.natCast_eq_natCast_iff]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hq.one_lt]
  refine (orderOf_eq_iff (by decide : 0 < 8)).mpr ⟨(test _).mpr h8, ?_⟩
  rintro (_|i) hi hp
  · omega
  rw [Ne, test]
  simpa using List.all_eq_true.mp hn i (List.mem_range.mpr (by omega))

def liftRow {l T : ℕ} [NeZero T] (hl : l ∣ T) (b : ℕ) (hits : List (ℕ × ℕ)) :=
  Finset.univ.filter fun r : ZMod T => (red hl r).val ∈ survivorsList b l hits

/-- Testing the actual powers at period T gives precisely the lifted short list. -/
theorem lift_period {l T b : ℕ} [NeZero T] [NeZero l] (hl : l ∣ T)
    (hits : List (ℕ × ℕ)) (period : hits.all (fun (p,_) => b^l % p == 1) = true) :
    (univ.filter fun r : ZMod T => hits.all fun hit => b^r.val % hit.1 != b^hit.2 % hit.1) =
      liftRow hl b hits := by
  ext r
  have e : (red hl r).val = r.val % l := by
    rw [← ZMod.val_natCast, ← map_natCast (red hl), ZMod.natCast_zmod_val]
  simp only [liftRow, mem_filter, mem_univ, true_and, survivorsList, List.mem_filter,
    List.mem_range, ZMod.val_lt, List.all_eq_true]
  apply forall_congr'
  rintro ⟨p,j⟩
  apply forall_congr'
  intro hj
  have hp : b^l % p = 1 := eq_of_beq (List.all_eq_true.mp period (p,j) hj)
  have pow : (b : ZMod p)^l = 1 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, hp, Nat.cast_one]
  have same : b^r.val % p = b^(red hl r).val % p := by
    change Nat.ModEq p _ _
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, e]
    exact pow_eq_pow_mod _ pow
  simp only [same]
  rfl

theorem lift_facts {l T b : ℕ} [NeZero T] [NeZero l] (hl : l ∣ T)
    (h4 : 4 ∣ l) (hm : 4 ∣ T) (hits : List (ℕ × ℕ)) :
    #(liftRow hl b hits) * l = (survivorsList b l hits).length * T ∧
    ∀ r ∈ liftRow hl b hits, ∃ j ∈ survivorsList b l hits, red hm r = (j : ZMod 4) := by
  constructor
  · let s := survivorsList b l hits
    have nd : s.Nodup := List.nodup_range.filter _
    have maps : Set.MapsTo (fun r => (red hl r).val) ↑(liftRow hl b hits) ↑s.toFinset :=
      fun _ hr => List.mem_toFinset.mpr (mem_filter.mp hr).2
    rw [card_eq_sum_card_fiberwise maps]
    have fiber (j) (hj : j ∈ s.toFinset) :
        #{r ∈ liftRow hl b hits | (red hl r).val = j} = T / l := by
      have mem := List.mem_toFinset.mp hj
      have lt : j < l := List.mem_range.mp (List.mem_filter.mp mem).1
      rw [← card_fiber_red hl (j : ZMod l)]
      congr 1
      ext r
      simp only [liftRow, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_,e⟩
        rw [← e, ZMod.natCast_zmod_val]
      · intro e
        rw [e, ZMod.val_natCast_of_lt lt]
        exact ⟨mem,rfl⟩
    rw [sum_congr rfl fiber, sum_const, smul_eq_mul, List.toFinset_card_of_nodup nd,
      mul_assoc, Nat.div_mul_cancel hl]
  · intro r hr
    refine ⟨_, (mem_filter.mp hr).2, ?_⟩
    have e : (red h4).comp (red hl) = red hm := RingHom.ext_zmod _ _
    rw [← e, RingHom.comp_apply, ← map_natCast (red h4), ZMod.natCast_zmod_val]

/-- Conditional Corollary 4. Apply a checked row to a finite law. The full partition and the enclosure
of the critical fraction are inputs, not bundled with the small certificate. -/
theorem corollary {n T : ℕ} {D g : Fin n → ℕ} [NeZero T] [∀ i, NeZero (D i)]
    [∀ i, NeZero (g i)] (hD : ∀ i, D i ∣ T) (hd : ∀ i, g i ∣ D i)
    (hm : 4 ∣ T) (hg : ∀ i, g i ∣ 4)
    {A : Type} [Fintype A] (R : A → Finset (ZMod T))
    (E : A → ∀ i, Finset (ZMod (D i))) (a : A)
    (u : Fin n) (eg : g u = 4) (h8 : 8 ∣ D u)
    {b q l lo : ℕ} {hits : List (ℕ × ℕ)} {rs : List ℕ}
    (hw : witness b q l hits rs lo = true)
    (hl : l ∣ T) (base : R a = univ.filter fun r : ZMod T =>
      hits.all fun hit => b^r.val % hit.1 != b^hit.2 % hit.1)
    (active : E a u = excluded b (D u) (1 : ZMod q))
    (inactive : ∀ i, i ≠ u → E a i = ∅)
    (c k : ℝ) (hk : 0 < k)
    (lower : (lo : ℝ) / 100000000 < c / (k*T))
    (upper : c / (k*T) < ((lo : ℝ)+1) / 100000000) :
    (expectation fun x => B hD (R x) (E x) hd (cap c k)) <
      (expectation fun x => B hD (R x) (E x) (g := fun _ => 1)
        (fun _ => one_dvd _) (cap c k)) := by
  have : Nonempty A := ⟨a⟩
  apply (finite_strict hD hd (h := fun _ => 1) _ (fun _ => one_dvd _) R E c k).mpr
  refine ⟨a,?_⟩
  apply (strict_iff hD (R a) (E a) hd (h := fun _ => 1) _ (fun _ => one_dvd _) c k).mp
  have ho := witness_order hw
  simp only [witness,Bool.and_eq_true,decide_eq_true_eq] at hw
  have he := active.trans (excluded_eight h8 (primeTest_sound (by tauto)) ho)
  have hlpos : 0 < l := Nat.pos_of_dvd_of_pos hl (NeZero.pos T)
  let : NeZero l := ⟨hlpos.ne'⟩
  have eq : survivorsList b l hits = rs := eq_of_beq (by tauto)
  have H := lift_facts (b := b) hl (Nat.dvd_of_mod_eq_zero (eq_of_beq (by tauto))) hm hits
  rw [lift_period hl hits (by tauto)] at base
  rw [← base,eq] at H
  obtain ⟨rep,lifted⟩ := H
  have left : rs.length * 100000000 < 2*l*lo := by tauto
  have right : l*(lo+1) < rs.length * 100000000 := by tauto
  have low : (rs.length : ℝ) * 100000000 < 2*l*lo := by exact_mod_cast left
  have high : (l : ℝ)*(lo+1) < rs.length * 100000000 := by exact_mod_cast right
  have rep' : (#(R a) : ℝ) * l = rs.length * T := by exact_mod_cast rep
  have hp : (0 : ℝ) < k*T := mul_pos hk (by exact_mod_cast NeZero.pos T)
  have lp : (0 : ℝ) < l := by positivity
  rw [div_lt_div_iff₀ (by norm_num) hp] at lower
  rw [div_lt_div_iff₀ hp (by norm_num)] at upper
  apply row_strict hD hd hm hg _ _ u eg h8 he inactive (rs.headD 0) _ c k
  · apply lt_of_mul_lt_mul_right _ lp.le
    linarith only [mul_lt_mul_of_pos_right low hp, mul_lt_mul_of_pos_right lower lp,
      congrArg (· * k) rep']
  · apply lt_of_mul_lt_mul_right _ lp.le
    linarith only [mul_lt_mul_of_pos_right high hp,mul_lt_mul_of_pos_right upper lp,
      congrArg (· * k) rep']
  · intro r hr
    obtain ⟨j,hj,e⟩ := lifted r hr
    rw [e,ZMod.natCast_eq_natCast_iff]
    exact eq_of_beq (List.all_eq_true.mp hw.2 j hj)
end H1
