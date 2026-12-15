/- Copyright 2026 Rustam Salavatov
SPDX-License-Identifier: Apache-2.0
-/
module

public import H1.Profile
public import H1.Means

@[expose] public section
namespace H1
open Finset
noncomputable section
variable {n T m : ℕ} {D g h : Fin n → ℕ} [∀ u, NeZero (D u)]
  (hD : ∀ u, D u ∣ T) (R : Finset (ZMod T)) (E : ∀ u, Finset (ZMod (D u)))

def X (t : ∀ u, ZMod (D u)) : ℝ := survivors D hD R E t
def Y (hd : ∀ u, g u ∣ D u) := cond (cls hd) (X hD R E)
def B (hd : ∀ u, g u ∣ D u) (f : ℝ → ℝ) :=
  (∑ t, f (Y hD R E hd t)) / ∏ u, (D u : ℝ)

theorem exact_profile [NeZero m] [∀ u, NeZero (g u)] (hm : m ∣ T)
    (hd : ∀ u, g u ∣ D u) (hg : ∀ u, g u ∣ m) (t : ∀ u, ZMod (D u)) :
    Y hD R E hd t =
      ∑ s : ZMod m, (profile hm R s : ℝ) *
        ∏ u, survivalFactor (hd u) (hg u) (E u) s (cls hd t u) := by
  have hc : #(cell (cls hd) t) = ∏ u, D u / g u := by
    rw [cell,cls_fiber,Fintype.card_piFinset]
    exact prod_congr rfl fun _ _ => card_fiber_red _ _
  have hp : (0 : ℝ) < #(cell (cls hd) t) := by exact_mod_cast card_pos.mpr ⟨t,self_mem _ _⟩
  rw [hc,Nat.cast_prod] at hp
  unfold Y cond avg X
  rw [hc,Nat.cast_prod,cell,fiber_sum hm hd hg hD R E, mul_div_cancel_left₀ _ hp.ne']

omit [∀ u, NeZero (D u)] in
theorem refinement (hd : ∀ u, g u ∣ D u) (he : ∀ u, h u ∣ D u) (hh : ∀ u, h u ∣ g u)
    (x y : ∀ u, ZMod (D u)) (e : cls hd x = cls hd y) : cls he x = cls he y := by
  funext u
  have ee : (red (hh u)).comp (red (hd u)) = red (he u) := RingHom.ext_zmod _ _
  exact (DFunLike.congr_fun ee (x u)).symm.trans
    ((congrArg (red (hh u)) (congrFun e u)).trans (DFunLike.congr_fun ee (y u)))

theorem scalar (f : ℝ → ℝ) :
    B hD R E (g := fun _ => 1) (fun _ => one_dvd _) f = jensenBound D R E f := by
  have den : (0 : ℝ) < ∏ u, (D u : ℝ) := prod_pos fun u _ => by exact_mod_cast NeZero.pos (D u)
  let one : Fin n → ℕ := fun _ => 1
  have ho : ∀ u, one u ∣ D u := fun _ => one_dvd _
  let : ∀ u, NeZero (one u) := fun _ => ⟨one_ne_zero⟩
  have ey (t) : Y hD R E ho t = #R * ∏ u, (1 - (#(E u) : ℝ) / D u) := by
    rw [exact_profile hD R E (one_dvd T) ho (fun _ => dvd_refl 1)]
    simp [profile,survivalFactor,one,show ∀ x y : ZMod 1, x = y ↔ True from fun _ _ => iff_true_intro (Subsingleton.elim _ _),div_eq_mul_inv,mul_comm]
  unfold B jensenBound
  simp_rw [ey]
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_pi]
  simp only [ZMod.card,Nat.cast_prod]
  exact mul_div_cancel_left₀ _ den.ne'

theorem chain [NeZero T] [∀ u, NeZero (g u)] [∀ u, NeZero (h u)]
    (hd : ∀ u, g u ∣ D u) (he : ∀ u, h u ∣ D u) (hh : ∀ u, h u ∣ g u)
    (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Icc 0 (T : ℝ)) f) :
    exactAvg D hD R E f ≤ B hD R E hd f ∧ B hD R E hd f ≤ B hD R E he f ∧
    B hD R E he f ≤ jensenBound D R E f := by
  have hx (t) : X hD R E t ∈ Set.Icc 0 (T : ℝ) := by
    refine ⟨Nat.cast_nonneg _,?_⟩
    unfold X survivors
    exact_mod_cast (card_filter_le R _).trans (by simpa [ZMod.card] using card_le_univ R)
  have den : (0 : ℝ) < ∏ u, (D u : ℝ) := prod_pos fun u _ => by exact_mod_cast NeZero.pos (D u)
  let one : Fin n → ℕ := fun _ => 1
  have ho : ∀ u, one u ∣ D u := fun _ => one_dvd _
  let : ∀ u, NeZero (one u) := fun _ => ⟨one_ne_zero⟩
  refine ⟨div_le_div_of_nonneg_right (jensen (cls hd) (X hD R E) _ f hf hx rfl) den.le,
    div_le_div_of_nonneg_right (compare _ _ (refinement hd he hh) _ f hf hx) den.le,?_⟩
  rw [← scalar hD R E]
  exact div_le_div_of_nonneg_right (compare _ _ (refinement he ho (fun _ => one_dvd _)) _ f hf hx) den.le

theorem strict_iff [∀ u, NeZero (g u)] [∀ u, NeZero (h u)]
    (hd : ∀ u, g u ∣ D u) (he : ∀ u, h u ∣ D u) (hh : ∀ u, h u ∣ g u)
    (c k : ℝ) :
    B hD R E hd (cap c k) < B hD R E he (cap c k) ↔
    ∃ x y, cls he x = cls he y ∧ k * Y hD R E hd x < c ∧ c < k * Y hD R E hd y := by
  have den : (0 : ℝ) < ∏ u, (D u : ℝ) := prod_pos fun u _ => by exact_mod_cast NeZero.pos (D u)
  unfold B
  rw [div_lt_div_iff_of_pos_right den]
  exact strict _ _ (refinement hd he hh) _ c k
end
end H1
