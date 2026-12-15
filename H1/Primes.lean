/- Copyright 2026 Rustam Salavatov
SPDX-License-Identifier: Apache-2.0
-/
module

public import H1.Converse

@[expose] public section
namespace H1
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J] {T : ℕ} [NeZero T]
  {D g : I → ℕ} [∀ i, NeZero (D i)] [∀ i, NeZero (g i)] (hD : ∀ i, D i ∣ T)
  (hd : ∀ i, g i ∣ D i) (P : I → Finset J) (q : J → ℕ) (b : ℕ)

def ord (p : J) := orderOf (b : ZMod (q p))
def hits (a : ∀ p, ZMod (q p)) (i : I) : Set (ZMod (D i)) :=
  {x | ∃ p ∈ P i, (b : ZMod (q p)) ^ x.val = a p}

theorem primes_iff (base : I) (hbase : g base = D base) (hq : ∀ p, (q p).Prime)
    (parts : Pairwise fun i j => Disjoint (P i) (P j))
    (hb : ∀ p, IsUnit (b : ZMod (q p))) (hex : ∀ i, D i = (P i).lcm (ord q b)) :
    Stable hD hd base (Set.range (hits (D := D) P q b)) ↔ ∀ u, u ≠ base → G D u ∣ g u := by
  classical
  refine ⟨fun hs u hu => ?_,fun h => stable_of_dvd hD hd base hbase h _⟩
  have nz (p : J) : ord q b p ≠ 0 := by
    let : Fact (q p).Prime := ⟨hq p⟩
    obtain ⟨a,ha⟩ := hb p
    unfold ord
    rw [← ha, orderOf_units]
    exact (orderOf_pos a).ne'
  have dv (j : I) (p) (hp : p ∈ P j) : ord q b p ∣ D j := by
    rw [hex]; exact Finset.dvd_lcm hp
  apply (G_test _ (fun _ => NeZero.ne _) u (NeZero.ne _)).mpr
  intro i hi
  rw [hex i,gcd_many _ _ nz (NeZero.ne _) (NeZero.ne _)]
  intro r hr
  rw [Nat.gcd_comm,hex u,gcd_many _ _ nz (nz r) (NeZero.ne _)]
  intro p hp
  rw [Nat.gcd_comm]
  let F := Set.range (hits (D := D) P q b)
  have realize (S : I → J → Prop) [∀ j l, Decidable (S j l)] :
      (fun j => {x : ZMod (D j) | ∃ l ∈ P j, S j l ∧ ord q b l ∣ x.val}) ∈ F := by
    refine ⟨fun l => if ∃ j, l ∈ P j ∧ S j l then 1 else 0,?_⟩
    funext j
    ext x
    change (∃ p ∈ P j, (b : ZMod (q p)) ^ x.val = (if ∃ k, p ∈ P k ∧ S k p then 1 else 0)) ↔
      ∃ l ∈ P j, S j l ∧ ord q b l ∣ x.val
    apply exists_congr
    intro l
    let : Fact (q l).Prime := ⟨hq l⟩
    apply and_congr_right
    intro hl
    have unique : (∃ k, l ∈ P k ∧ S k l) ↔ S j l := by
      refine ⟨?_, fun h => ⟨j,hl,h⟩⟩
      rintro ⟨k,hk,hs⟩
      have e : k = j := by
        by_contra ne
        exact Finset.disjoint_left.mp (parts ne) hk hl
      exact e ▸ hs
    simp only [unique]
    by_cases h : S j l
    · simp [h,ord,orderOf_dvd_iff_pow_eq_one]
    · simp [h,(hb l).pow x.val |>.ne_zero]
  have single (j : I) (l : J) (hl : l ∈ P j) : mask (D := D) j (ord q b l) ∈ F := by
    have H := realize (fun k a => k = j ∧ a = l)
    convert H using 1
    funext k
    ext x
    simp [mask]
    grind
  apply pair_needed hD hd hs u i hu hi (dv u p hp) (dv i r hr) (single u p hp) (single i r hr)
  have H := realize (fun k a => (k = u ∧ a = p) ∨ (k = i ∧ a = r))
  convert H using 1
  funext k
  ext x
  change ((k = u ∧ ord q b p ∣ x.val) ∨ (k = i ∧ ord q b r ∣ x.val)) ↔
    ∃ l ∈ P k, ((k = u ∧ l = p) ∨ (k = i ∧ l = r)) ∧ ord q b l ∣ x.val
  grind
end
end H1
