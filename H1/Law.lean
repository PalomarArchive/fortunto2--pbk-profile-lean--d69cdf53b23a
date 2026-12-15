/- Copyright 2026 Rustam Salavatov
SPDX-License-Identifier: Apache-2.0
-/
module

public import H1.Chain

@[expose] public section
namespace H1
open Finset
noncomputable section

def baseR (b T : ℕ) [NeZero T] {M : ℕ} (a : ZMod M) : Finset (ZMod T) := by
  classical
  exact {r | IsUnit (a - (b : ZMod M)^r.val)}

def excluded (b d : ℕ) [NeZero d] {M : ℕ} (a : ZMod M) : Finset (ZMod d) := by
  classical
  exact {r | ¬ IsUnit (a - (b : ZMod M)^r.val)}

def rotate {M : ℕ} (x : ZMod M) (hx : IsUnit x) : Equiv.Perm (ZMod M) where
  toFun a := x*a
  invFun a := ↑(hx.unit⁻¹)*a
  left_inv a := by change ↑(hx.unit⁻¹) * (↑hx.unit * a) = a; rw [← mul_assoc,Units.inv_mul,one_mul]
  right_inv a := by change ↑hx.unit * (↑(hx.unit⁻¹) * a) = a; rw [← mul_assoc,Units.mul_inv,one_mul]

theorem shift_test {M d b : ℕ} [NeZero d] (hb : IsUnit (b : ZMod M))
    (hp : (b : ZMod M)^d = 1) (a : ZMod M) (r t : ZMod d) :
    r - t ∉ excluded b d a ↔ r ∉ excluded b d ((b : ZMod M)^t.val*a) := by
  have eq : (b : ZMod M)^r.val = (b : ZMod M)^t.val * (b : ZMod M)^(r-t).val := by
    rw [← pow_add,pow_eq_pow_mod (t.val + (r-t).val) hp,← ZMod.val_add,add_sub_cancel]
  simp only [excluded,mem_filter,mem_univ,true_and,not_not]
  rw [eq,← mul_sub,IsUnit.mul_iff,and_iff_right (hb.pow _)]

variable {n T : ℕ} [NeZero T] {D : Fin n → ℕ} [∀ u, NeZero (D u)]
    (hD : ∀ u, D u ∣ T) (b : ℕ) (M : Fin n → ℕ) [∀ u, NeZero (M u)]

def unitsE (a : ∀ u, ZMod (M u)) (u : Fin n) := excluded b (D u) (a u)

omit [NeZero T] in
theorem law (hb : ∀ u, IsUnit (b : ZMod (M u))) (hp : ∀ u, (b : ZMod (M u))^(D u) = 1)
    (R : Finset (ZMod T)) (f : ℝ → ℝ) :
    (∑ a, f (X hD R (unitsE b M a) 0)) =
      ∑ a, exactAvg D hD R (unitsE b M a) f := by
  have den : (0 : ℝ) < ∏ u, (D u : ℝ) := prod_pos fun u _ => by exact_mod_cast NeZero.pos (D u)
  have eq (t : ∀ u, ZMod (D u)) :
      (∑ a, f (X hD R (unitsE b M a) t)) = ∑ a, f (X hD R (unitsE b M a) 0) := by
    apply Fintype.sum_equiv (Equiv.piCongrRight (fun u => rotate _ ((hb u).pow (t u).val)))
    intro a
    unfold X survivors
    simp only [Pi.zero_apply,sub_zero]
    congr 3
    ext r
    simp only [mem_filter]
    apply and_congr_right
    intro _
    exact forall_congr' fun u => shift_test (hb u) (hp u) (a u) _ _
  unfold exactAvg
  rw [← sum_div,sum_comm]
  change _ = (∑ t, ∑ a, f (X hD R (unitsE b M a) t)) / _
  simp_rw [eq]
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_pi]
  simp only [ZMod.card,Nat.cast_prod,mul_div_cancel_left₀ _ den.ne']

def expectation {A : Type} [Fintype A] (F : A → ℝ) := avg univ F

theorem finite_chain {Mb : ℕ} [NeZero Mb] {g h : Fin n → ℕ}
    [∀ u, NeZero (g u)] [∀ u, NeZero (h u)]
    (hb : ∀ u, IsUnit (b : ZMod (M u))) (hp : ∀ u, (b : ZMod (M u))^(D u) = 1)
    (hd : ∀ u, g u ∣ D u) (he : ∀ u, h u ∣ D u) (hh : ∀ u, h u ∣ g u)
    (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Icc 0 (T : ℝ)) f) :
    let R := fun a : ZMod Mb => baseR b T a
    let E := unitsE (D := D) b M
    (expectation fun a => expectation fun x => f (X hD (R a) (E x) 0)) ≤
      (expectation fun a => expectation fun x => B hD (R a) (E x) hd f) ∧
    (expectation fun a => expectation fun x => B hD (R a) (E x) hd f) ≤
      (expectation fun a => expectation fun x => B hD (R a) (E x) he f) ∧
    (expectation fun a => expectation fun x => B hD (R a) (E x) he f) ≤
      (expectation fun a => expectation fun x => jensenBound D (R a) (E x) f) := by
  intro R E
  have H (a x) := chain hD (R a) (E x) hd he hh f hf
  unfold expectation avg
  refine ⟨?_,?_,?_⟩ <;> apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _) <;>
    refine sum_le_sum fun a _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  · rw [law hD b M hb hp (R a) f]
    exact sum_le_sum fun x _ => (H a x).1
  · exact sum_le_sum fun x _ => (H a x).2.1
  · exact sum_le_sum fun x _ => (H a x).2.2
end
end H1
