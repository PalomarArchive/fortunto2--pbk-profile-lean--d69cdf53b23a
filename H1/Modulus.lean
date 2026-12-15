/- Copyright 2026 Rustam Salavatov
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib

@[expose] public section
namespace H1
open Finset

theorem gcd_lcm_test {x a b z : ℕ} (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hz : z ≠ 0) :
    x.gcd (a.lcm b) ∣ z ↔ x.gcd a ∣ z ∧ x.gcd b ∣ z := by
  have hab := Nat.lcm_ne_zero ha hb
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left hx) hz,
      ← Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left hx) hz,
      ← Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left hx) hz,
      Nat.factorization_gcd hx hab, Nat.factorization_lcm ha hb,
      Nat.factorization_gcd hx ha, Nat.factorization_gcd hx hb]
  have dist (a b c : ℕ →₀ ℕ) : a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
    ext i
    simp [Finsupp.inf_apply,Finsupp.sup_apply,inf_sup_left]
  rw [dist,sup_le_iff]

theorem gcd_many {I : Type} (s : Finset I) (D : I → ℕ) (hD : ∀ i, D i ≠ 0)
    {x z : ℕ} (hx : x ≠ 0) (hz : z ≠ 0) :
    x.gcd (s.lcm D) ∣ z ↔ ∀ i ∈ s, x.gcd (D i) ∣ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [lcm_insert]
    change x.gcd (Nat.lcm (D a) (s.lcm D)) ∣ z ↔ _
    rw [gcd_lcm_test hx (hD a) (Finset.lcm_ne_zero_iff.mpr (fun i _ => hD i)) hz, ih]
    simp

variable {I : Type} [Fintype I] [DecidableEq I]
def others (D : I → ℕ) (u : I) := (univ.erase u).lcm D
def G (D : I → ℕ) (u : I) := Nat.gcd (D u) (others D u)
def starMod (D : I → ℕ) (base : I) := (univ.erase base).lcm (G D)

theorem G_test (D : I → ℕ) (hD : ∀ i, D i ≠ 0) (u : I) {m : ℕ} (hm : m ≠ 0) :
    G D u ∣ m ↔ ∀ i, i ≠ u → Nat.gcd (D u) (D i) ∣ m := by
  unfold G others
  rw [gcd_many _ D hD (hD u) hm]
  simp

theorem star_min (D : I → ℕ) (base : I) (m : ℕ) :
    starMod D base ∣ m ↔ ∀ u, u ≠ base → G D u ∣ m := by
  simp [starMod,Finset.lcm_dvd_iff]

theorem star_pairs (D : I → ℕ) (hD : ∀ i, D i ≠ 0) (base : I) {m : ℕ} (hm : m ≠ 0) :
    starMod D base ∣ m ↔ ∀ u i, i ≠ u → Nat.gcd (D u) (D i) ∣ m := by
  rw [star_min]
  constructor
  · intro h u i hi
    by_cases e : u = base
    · rw [Nat.gcd_comm]
      exact (G_test D hD i hm).mp (h i (by grind)) u (Ne.symm hi)
    exact (G_test D hD u hm).mp (h u e) i hi
  · exact fun h u _ => (G_test D hD u hm).mpr (h u)

theorem star_eq (D : I → ℕ) (hD : ∀ i, D i ≠ 0) (base : I) :
    starMod D base = univ.offDiag.lcm (fun p : I × I => Nat.gcd (D p.1) (D p.2)) := by
  apply Nat.dvd_antisymm
  · apply (star_pairs D hD base (Finset.lcm_ne_zero_iff.mpr
      (fun p _ => Nat.gcd_ne_zero_left (hD p.1)))).mpr
    intro u i hi
    exact Finset.dvd_lcm (b := (u,i)) (by simp [Ne.symm hi])
  · have nz : starMod D base ≠ 0 :=
      Finset.lcm_ne_zero_iff.mpr fun u _ => Nat.gcd_ne_zero_left (hD u)
    apply Finset.lcm_dvd
    rintro ⟨u,i⟩ hp
    exact (star_pairs D hD base nz).mp (dvd_refl _) u i (Ne.symm (mem_offDiag.mp hp).2.2)

theorem star_gcd (D : I → ℕ) (hD : ∀ i, D i ≠ 0) (base u : I) (hu : u ≠ base) :
    Nat.gcd (D u) (starMod D base) = G D u := by
  apply Nat.dvd_antisymm
  · have hn : G D u ≠ 0 := Nat.gcd_ne_zero_left (hD u)
    apply (gcd_many _ (G D) (fun i => Nat.gcd_ne_zero_left (hD i)) (hD u) hn).mpr
    intro i _
    by_cases e : i = u
    · subst i
      exact Nat.gcd_dvd_right _ _
    exact dvd_trans (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
      ((G_test D hD u hn).mp (dvd_refl _) i e)
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((star_min D base _).mp (dvd_refl _) u hu)
end H1
