/- Copyright 2026 Rustam Salavatov
SPDX-License-Identifier: Apache-2.0
-/
module

public import Std

@[expose] public section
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
    [2,14] 4464563 = true := by decide +kernel
theorem row5 : witness 5 313 12 [(3,0),(31,1),(13,3),(7,3)] [5] 6540467 = true := by decide +kernel
theorem row6 : witness 6 1297 12 [(7,0),(43,2),(37,3),(31,3)] [1] 7281389 = true := by decide +kernel
theorem row7 : witness 7 1201 36 [(19,0),(5,3),(43,4),(37,8),(1063,7),(13,2),(181,8)]
    [1,5,13,29] 7907830 = true := by decide +kernel
theorem row10 : witness 10 73 12 [(11,0),(37,2),(101,3)] [1,9] 9357293 = true := by decide +kernel
end H1
