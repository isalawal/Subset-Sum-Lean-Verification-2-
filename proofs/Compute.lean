import Correlation
namespace Stage47
set_option maxRecDepth 65536

def largeError : ℤ := 160000000000000000000000000000
def Kbound := Box.mk 5950779300000000000000000000000000000000
                     5950779600000000000000000000000000000000 true
def bitlog (x : Box) := divide (ln x) lambdab
def zBox (n z : ℕ) := scaleDown (total (raw z) n) n
def normBox (n rz sz : ℕ) (g : ℤ) :=
  add (bitlog (widen (zBox n rz) (32*g))) (bitlog (widen (zBox n sz) (32*g)))

def outerBox (cosx C H K : Box) : Box × Box :=
  let y := divide H C
  let L := bitlog C
  let u := sub (add (mul (sub κb (whole 1)) y) L) K
  let w := add (sub (mul (sub (whole 2) κb) y) (mul (whole 2) L)) K
  let fac := add (whole 2) (mul (whole 2) cosx)
  (mul fac (ex (mul lambdab (mul pb (sub Δb u)))),
   mul fac (ex (mul lambdab (mul qb (sub (mul αb w) u)))))
def elem (ct c h : ℕ) (g : ℤ) (K : Box) (i : ℕ) :=
  outerBox (guess ct i (2*D) 1000000000000) (widen (cGuess c i) (256*g))
    (widen (hGuess h i) (2048*g)) K

def block (f : ℕ → Box × Box) (i n : ℕ) :=
  (total (fun j => (f (i+j)).1) n,total (fun j => (f (i+j)).2) n)
def boundPair (a b : Box × Box) := fits a.1 b.1 && fits a.2 b.2
def finalLog (n : ℕ) (a : Box) (g : ℤ) :=
  bitlog (widen (scaleDown a n) (163840*g))
def below (a b : Box) := a.ok && b.ok && decide (a.hi < b.lo)
end Stage47
