/- Copyright 2026 Rustam Salavatov
SPDX-License-Identifier: Apache-2.0
Adapted from fortunto2/romanoff-profile-lean at 6e2dc14d5293a89937a07edcdb4d43b9bf9073e2.
Generalized profile definitions from RomanoffProfile/Defs and ExactProfile.
-/
module

public import Mathlib

@[expose] public section

/-! # Finite profile theorems for general-base Romanoff obstructions
This is the standalone statement file. See Solution for the proofs.
-/

-- Profile
namespace H1
open Finset
noncomputable section
abbrev red {T D : ℕ} (h : D ∣ T) : ZMod T →+* ZMod D := ZMod.castHom h (ZMod D)

def survivors {T n : ℕ} (D : Fin n → ℕ) (hD : ∀ u, D u ∣ T) (R : Finset (ZMod T))
    (E : ∀ u, Finset (ZMod (D u))) (t : ∀ u, ZMod (D u)) : ℕ :=
  #{r ∈ R | ∀ u, red (hD u) r - t u ∉ E u}

noncomputable def jensenBound {T n : ℕ} (D : Fin n → ℕ) (R : Finset (ZMod T))
    (E : ∀ u, Finset (ZMod (D u))) (φ : ℝ → ℝ) : ℝ :=
  φ (#R * ∏ u, (1 - (#(E u) : ℝ) / D u))

def profile {T m : ℕ} (hm : m ∣ T) (R : Finset (ZMod T)) (s : ZMod m) : ℕ :=
  #{r ∈ R | red hm r = s}

def survivalFactor {D g m : ℕ} (hd : g ∣ D) (hm : g ∣ m)
    (E : Finset (ZMod D)) (s : ZMod m) (c : ZMod g) : ℝ :=
  1 - (g : ℝ) / D * #{x ∈ E | red hd x = red hm s - c}

def cls {n : ℕ} {D g : Fin n → ℕ} (hd : ∀ u, g u ∣ D u)
    (t : ∀ u, ZMod (D u)) := fun u => red (hd u) (t u)

end
end H1

-- Means
namespace H1
open Finset
noncomputable section
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]

def cell (p : A → B) (a : A) := ({x | p x = p a} : Finset A)
def avg (s : Finset A) (X : A → ℝ) := (∑ x ∈ s, X x) / #s
def cond (p : A → B) (X : A → ℝ) (a : A) := avg (cell p a) X

def cap (c k x : ℝ) := min c (k*x)

end
end H1

-- Chain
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
        ∏ u, survivalFactor (hd u) (hg u) (E u) s (cls hd t u) := by sorry

theorem scalar (f : ℝ → ℝ) :
    B hD R E (g := fun _ => 1) (fun _ => one_dvd _) f = jensenBound D R E f := by sorry

end
end H1

-- Law
namespace H1
open Finset
noncomputable section

def baseR (b T : ℕ) [NeZero T] {M : ℕ} (a : ZMod M) : Finset (ZMod T) := by
  classical
  exact {r | IsUnit (a - (b : ZMod M)^r.val)}

def excluded (b d : ℕ) [NeZero d] {M : ℕ} (a : ZMod M) : Finset (ZMod d) := by
  classical
  exact {r | ¬ IsUnit (a - (b : ZMod M)^r.val)}

variable {n T : ℕ} [NeZero T] {D : Fin n → ℕ} [∀ u, NeZero (D u)]
    (hD : ∀ u, D u ∣ T) (b : ℕ) (M : Fin n → ℕ) [∀ u, NeZero (M u)]

def unitsE (a : ∀ u, ZMod (M u)) (u : Fin n) := excluded b (D u) (a u)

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
      (expectation fun a => expectation fun x => jensenBound D (R a) (E x) f) := by sorry

end
end H1

-- Modulus
namespace H1
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]
def others (D : I → ℕ) (u : I) := (univ.erase u).lcm D
def G (D : I → ℕ) (u : I) := Nat.gcd (D u) (others D u)
def starMod (D : I → ℕ) (base : I) := (univ.erase base).lcm (G D)

theorem star_pairs (D : I → ℕ) (hD : ∀ i, D i ≠ 0) (base : I) {m : ℕ} (hm : m ≠ 0) :
    starMod D base ∣ m ↔ ∀ u i, i ≠ u → Nat.gcd (D u) (D i) ∣ m := by sorry

theorem star_eq (D : I → ℕ) (hD : ∀ i, D i ≠ 0) (base : I) :
    starMod D base = univ.offDiag.lcm (fun p : I × I => Nat.gcd (D p.1) (D p.2)) := by sorry

theorem star_gcd (D : I → ℕ) (hD : ∀ i, D i ≠ 0) (base u : I) (hu : u ≠ base) :
    Nat.gcd (D u) (starMod D base) = G D u := by sorry

end H1

-- Overlap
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
        (fun i => E i.succ) (fun i => t i.succ) : ℝ) := by sorry

end
end H1

-- Converse
namespace H1
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {T : ℕ} [NeZero T]
  {D g : I → ℕ} [∀ i, NeZero (D i)] [∀ i, NeZero (g i)] (hD : ∀ i, D i ∣ T)
  (hd : ∀ i, g i ∣ D i)

def Stable (base : I) (F : Set (∀ i, Set (ZMod (D i)))) :=
  ∀ E ∈ F, ∀ t : ∀ i, ZMod (D i), t base = 0 →
    cond (obs hd) (count hD E) t = count hD E t

theorem arbitrary_iff (base : I) (hb : g base = D base) :
    Stable hD hd base Set.univ ↔ ∀ u, u ≠ base → G D u ∣ g u := by sorry

end
end H1

-- Primes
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
    Stable hD hd base (Set.range (hits (D := D) P q b)) ↔ ∀ u, u ≠ base → G D u ∣ g u := by sorry

end
end H1

-- Strict
namespace H1
open Finset
noncomputable section

variable {n T : ℕ} {D g h : Fin n → ℕ} [NeZero T] [∀ u, NeZero (D u)]
  [∀ u, NeZero (g u)] (hD : ∀ u, D u ∣ T)
  (hd : ∀ u, g u ∣ D u)

theorem finite_strict {A : Type} [Fintype A] [Nonempty A] [∀ i, NeZero (h i)]
    (he : ∀ i, h i ∣ D i) (hh : ∀ i, h i ∣ g i)
    (R : A → Finset (ZMod T)) (E : A → ∀ i, Finset (ZMod (D i))) (c k : ℝ) :
    (expectation fun a => B hD (R a) (E a) hd (cap c k)) <
      (expectation fun a => B hD (R a) (E a) he (cap c k)) ↔
    ∃ a x y, cls he x = cls he y ∧ k * Y hD (R a) (E a) hd x < c ∧
      c < k * Y hD (R a) (E a) hd y := by sorry

end
end H1

-- Witnesses
namespace H1

def survivorsList (b l : Nat) (hits : List (Nat × Nat)) :=
  (List.range l).filter fun r => hits.all fun (p,j) => Nat.pow b r % p != Nat.pow b j % p

-- Test all possible divisors from 2 through ⌊√p⌋.
def primeTest (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range (Nat.sqrt p + 1)).all (fun d => d < 2 || p % d != 0)

def witness (b q l : Nat) (hits : List (Nat × Nat)) (rs : List Nat) (lo : Nat) : Bool :=
  -- Compare both eight-place endpoints with y/2 and y by cross multiplication.
  primeTest q && b % q != 0 && l % 4 == 0 &&
  decide (q :: hits.map Prod.fst).Nodup &&
  hits.all (fun (p,_) => primeTest p && b % p != 0) &&
  rs.length * 100000000 < 2 * l * lo && l * (lo+1) < rs.length * 100000000 &&
  (List.range 7).all (fun i => Nat.pow b (i+1) % q != 1) &&
  Nat.pow b 4 % q == q-1 && Nat.pow b 8 % q == 1 &&
  hits.all (fun (p,_) => Nat.pow b l % p == 1) &&
  survivorsList b l hits == rs && rs.all (fun r => r%4 == rs.headD 0 % 4)

theorem row3 : witness 3 41 36 [(13,0),(5,0),(7,1),(757,8),(73,10),(19,11),(37,5)]
    [2,14] 4464563 = true := by sorry

theorem row5 : witness 5 313 12 [(3,0),(31,1),(13,3),(7,3)] [5] 6540467 = true := by sorry

theorem row6 : witness 6 1297 12 [(7,0),(43,2),(37,3),(31,3)] [1] 7281389 = true := by sorry

theorem row7 : witness 7 1201 36 [(19,0),(5,3),(43,4),(37,8),(1063,7),(13,2),(181,8)]
    [1,5,13,29] 7907830 = true := by sorry

theorem row10 : witness 10 73 12 [(11,0),(37,2),(101,3)] [1,9] 9357293 = true := by sorry

end H1

-- Corollary
namespace H1
open Finset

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
        (fun _ => one_dvd _) (cap c k)) := by sorry

end H1
