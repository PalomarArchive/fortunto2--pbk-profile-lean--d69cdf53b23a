/- Copyright 2026 Rustam Salavatov
SPDX-License-Identifier: Apache-2.0
-/
module

public import H1.Modulus
public import H1.Chain

@[expose] public section
namespace H1
noncomputable section
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {T : ℕ} [NeZero T]
  {D g : I → ℕ} [∀ i, NeZero (D i)] (hD : ∀ i, D i ∣ T)
  (hd : ∀ i, g i ∣ D i)

def obs (t : ∀ i, ZMod (D i)) := fun i => red (hd i) (t i)
def count (E : ∀ i, Set (ZMod (D i))) (t : ∀ i, ZMod (D i)) : ℝ := by
  classical
  exact ∑ r : ZMod T, if ∀ i, red (hD i) r - t i ∉ E i then (1 : ℝ) else 0

/-- Pin part zero and absorb its exclusions into the base survivor set. -/
theorem count_survivors {n : ℕ} {d : Fin (n+1) → ℕ}
    (hdT : ∀ i, d i ∣ T) (E : ∀ i, Finset (ZMod (d i)))
    (t : ∀ i, ZMod (d i)) (ht : t 0 = 0) :
    count hdT (fun i => ↑(E i)) t =
      (survivors (fun i : Fin n => d i.succ) (fun i => hdT i.succ)
        (univ.filter fun r => red (hdT 0) r ∉ E 0)
        (fun i => E i.succ) (fun i => t i.succ) : ℝ) := by
  classical
  unfold count survivors
  rw [filter_filter, Finset.natCast_card_filter]
  refine sum_congr rfl fun r _ => ?_
  simp [Fin.forall_fin_succ, ht]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem lossless_iff {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → B) (F : A → ℝ) :
    cond p F = F ↔ ∀ t s, p t = p s → F t = F s := by
  constructor
  · intro h t s e
    have eq : cell p t = cell p s := by simp [cell,e]
    exact (congrArg (fun f : A → ℝ => f t) h).symm.trans
      ((show cond p F t = cond p F s by rw [cond,cond,eq]).trans (congrFun h s))
  · intro h
    funext t
    have hp : (0 : ℝ) < #(cell p t) := by exact_mod_cast card_pos.mpr ⟨t,self_mem _ _⟩
    unfold cond avg
    rw [sum_congr rfl (show ∀ s ∈ cell p t, F s = F t from
      fun s hs => h s t (mem_filter.mp hs).2),sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hp.ne']

omit [NeZero T] in
theorem compensate (h : ∀ i, G D i ∣ g i) (t s : ∀ i, ZMod (D i))
    (e : obs hd t = obs hd s) :
    ∃ v : ZMod T, ∀ i, red (hD i) v = s i - t i := by
  have aux (i : I) : ∃ v : ZMod T, red (hD i) v = s i - t i ∧
      ∀ j, j ≠ i → red (hD j) v = 0 := by
    let d := s i - t i
    have eq : (d.val : ZMod (g i)) = 0 := by
      have he : red (hd i) (t i) = red (hd i) (s i) := congrFun e i
      rw [← map_natCast (red (hd i)), ZMod.natCast_zmod_val]
      unfold d
      rw [map_sub,he,sub_self]
    have hc : d.val ≡ 0 [MOD G D i] :=
      Nat.ModEq.of_dvd (h i) ((ZMod.natCast_eq_natCast_iff _ 0 _).mp (by simpa using eq))
    obtain ⟨v,hv,h0⟩ := Nat.chineseRemainder' (n := D i) (m := others D i) hc
    refine ⟨v,?_,?_⟩
    · rw [map_natCast,(ZMod.natCast_eq_natCast_iff _ _ _).mpr hv,ZMod.natCast_zmod_val]
    · intro j hj
      have hj' : D j ∣ others D i := Finset.dvd_lcm (by simp [hj])
      rw [map_natCast,(ZMod.natCast_eq_natCast_iff _ _ _).mpr (h0.of_dvd hj'),Nat.cast_zero]
  choose v hv hv' using aux
  refine ⟨∑ i, v i, fun i => ?_⟩
  rw [map_sum,sum_eq_single i, hv]
  · exact fun j _ hj => hv' j i (Ne.symm hj)
  · simp

theorem overlap [∀ i, NeZero (g i)] (h : ∀ i, G D i ∣ g i)
    (E : ∀ i, Set (ZMod (D i))) :
    cond (obs hd) (count hD E) = count hD E := by
  classical
  apply (lossless_iff _ _).mpr
  intro t s he
  obtain ⟨v,hv⟩ := compensate hD hd h t s he
  unfold count
  apply Fintype.sum_equiv (Equiv.addRight v)
  intro r
  have eq (i : I) : red (hD i) (r + v) - s i = red (hD i) r - t i := by
    rw [map_add,hv]; abel
  simp only [Equiv.coe_addRight,eq]

end
end H1
