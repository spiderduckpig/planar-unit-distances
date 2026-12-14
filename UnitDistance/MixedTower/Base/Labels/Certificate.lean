module

public import UnitDistance.MixedTower.Base.Labels.Pair

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-!
# Local squareclass certificates in integral coordinates

We verify congruences modulo 32, 3 and 5 after multiplication by a
factor that is a unit at the place under consideration. At 2 this factor
is a power of the indicator polynomial in the two splitting coordinates
ω and w. The exponent 10 kills the other three components modulo 32.
-/

noncomputable section
namespace UnitDistance.MixedTower.Base.Labels
open UnitDistance.MixedTower.Groups

def dyBits (k : Fin 4) (n : Fin 11) (j : Fin 4) := bits (label (dy k) j) n
def tmBits (k : Fin 3) (n : Fin 11) (j : Fin 2) := bits (label (tame k) j) n

def dyPiC (k : Fin 4) : Oct := ![-1-iC,3+3*iC,-1+iC,3-3*iC] k
def tmPiC (k : Fin 3) : Oct := ![(1+iC)*zC,iC*zC,zC] k
def tmUnitC (k : Fin 3) : Oct := if k=0 then 1+iC else 2

def omegaC := coords 0 0 1 0 0 0 0 0
def wC := coords 0 0 0 0 1 0 0 0

def dyFactor (k : Fin 4) : Oct :=
  ((if k=1 ∨ k=2 then 1-omegaC else omegaC) *
   (if k=1 ∨ k=3 then 1-wC else wC)) ^ 10

def tmFactor (k : Fin 3) : Oct := ![1,1+2*iC,1-2*iC] k

def tmPrime (k : Fin 3) : ℕ := if k=0 then 3 else 5

def dyRow : Fin 4 → Fin 11 → ℤ × ℤ × ℕ := ![
  ![(-4,-7,0),(-7,-4,0),(-2,1,0),(0,-1,0),(0,-1,2),(-1,0,1),(-1,0,1),(0,-3,1),(0,-1,1),(-2,-1,1),(-3,0,1)],
  ![(-3,4,0),(-7,-4,0),(-5,0,0),(-6,-3,0),(-6,-5,0),(-3,0,0),(-5,-6,0),(-7,2,0),(-7,-4,0),(-6,7,0),(-2,-5,0)],
  ![(-4,-7,0),(-7,-4,0),(-2,-1,0),(-1,0,0),(-6,5,0),(-5,6,0),(-2,1,0),(-6,-5,0),(-2,3,0),(-7,0,0),(0,-7,0)],
  ![(-2,1,0),(-2,5,0),(-5,0,0),(-3,-6,0),(-3,6,0),(-5,6,0),(-5,6,0),(-7,0,0),(-5,6,0),(-2,7,0),(-7,-8,0)]]

def dyCoord (k : Fin 4) (n : Fin 11) : Oct :=
  let e := dyRow k n
  coords e.1 e.2.1 0 0 0 0 0 0

def dyPow (k : Fin 4) (n : Fin 11) := (dyRow k n).2.2

def dyTarget (k : Fin 4) (n : Fin 11) : Oct :=
  dyClass (dyPiC k) (dyBits k n) * (dyPiC k ^ dyPow k n * dyCoord k n)^2

def zpoly (a b c d e f g h : ℤ) : Oct :=
  coords a b 0 0 0 0 0 0 + zC * (coords c d 0 0 0 0 0 0 +
    zC * (coords e f 0 0 0 0 0 0 + zC * coords g h 0 0 0 0 0 0))

def tmCoord : Fin 3 → Fin 11 → Oct := ![
  ![zpoly (-1) 0 1 (-1) 0 0 0 0,
    zpoly (-1) 1 0 (-1) 0 0 0 0,
    zpoly 0 (-1) 1 (-1) 0 0 0 0,
    zpoly (-1) 1 0 0 0 0 0 0,
    zpoly 0 (-1) 0 1 0 0 1 (-1),
    zpoly (-1) 1 1 0 (-1) 0 1 1,
    zpoly (-1) (-1) (-1) 0 (-1) 0 (-1) 1,
    zpoly (-1) 1 (-1) (-1) 1 (-1) (-1) (-1),
    zpoly (-1) (-1) (-1) 1 0 0 (-1) (-1),
    zpoly (-1) 1 0 1 0 0 1 (-1),
    zpoly (-1) (-1) (-1) (-1) 0 (-1) (-1) 0],
  ![zpoly (-1) 0 1 0 (-1) 0 (-1) 0,
    zpoly (-1) 0 (-1) 0 (-1) 0 1 0,
    zpoly (-2) 0 (-1) 0 2 0 (-1) 0,
    zpoly (-2) 0 0 0 0 0 0 0,
    zpoly (-2) 0 (-2) 0 1 0 (-2) 0,
    zpoly (-1) 0 1 0 (-1) 0 (-1) 0,
    zpoly (-2) 0 (-2) 0 2 0 (-2) 0,
    zpoly (-2) 0 (-2) 0 1 0 (-1) 0,
    zpoly (-2) 0 1 0 2 0 0 0,
    zpoly (-2) 0 1 0 1 0 (-2) 0,
    zpoly (-1) 0 (-2) 0 2 0 (-2) 0],
  ![zpoly (-1) 0 (-2) 0 1 0 (-2) 0,
    zpoly (-2) 0 (-1) 0 2 0 (-1) 0,
    zpoly (-2) 0 (-2) 0 (-2) 0 2 0,
    zpoly (-1) 0 0 0 0 0 0 0,
    zpoly (-2) 0 0 0 2 0 2 0,
    zpoly (-1) 0 1 0 1 0 1 0,
    zpoly (-1) 0 (-1) 0 (-1) 0 1 0,
    zpoly (-1) 0 1 0 (-2) 0 (-2) 0,
    zpoly (-1) 0 2 0 1 0 0 0,
    zpoly (-2) 0 0 0 (-2) 0 (-1) 0,
    zpoly (-2) 0 (-2) 0 (-1) 0 (-2) 0]]

def tmTarget (k : Fin 3) (n : Fin 11) : Oct :=
  tmClass (tmUnitC k) (tmPiC k) (tmBits k n) * tmCoord k n ^ 2

def quotient (a : Oct) (m : ℕ) :=
  coords (a.re.re.re / m) (a.re.re.im / m) (a.re.im.re / m) (a.re.im.im / m)
    (a.im.re.re / m) (a.im.re.im / m) (a.im.im.re / m) (a.im.im.im / m)

def dyDiff (k : Fin 4) (n : Fin 11) := dyFactor k * (unitC n - dyTarget k n)
def tmDiff (k : Fin 3) (n : Fin 11) := tmFactor k * (unitC n - tmTarget k n)

theorem dy_certificate (k : Fin 4) (n : Fin 11) :
    dyDiff k n = 32 * quotient (dyDiff k n) 32 ∧
    ¬ 2 ∣ (octNorm (dyCoord k n)).natAbs ∧ dyPow k n ≤ 2 := by
  fin_cases k <;> fin_cases n <;> decide +kernel

theorem tm_certificate (k : Fin 3) (n : Fin 11) :
    tmDiff k n = (tmPrime k : Oct) * quotient (tmDiff k n) (tmPrime k) ∧
    ¬ tmPrime k ∣ (octNorm (tmCoord k n)).natAbs := by
  fin_cases k <;> fin_cases n <;> decide +kernel

end UnitDistance.MixedTower.Base.Labels
