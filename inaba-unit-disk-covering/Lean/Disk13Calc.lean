import Std
local notation "ℕ" => Nat
local notation "ℤ" => Int
namespace Disk13.Trig
structure State where
  d : ℤ
  x : ℤ
  y : ℤ
  u : ℤ
  v : ℤ

def init : State := ⟨1, 1, 0, 0, 0⟩

def step (p q : ℤ) (s : State) (n : ℕ) : State :=
  let k := ((n:ℤ)+1)*q
  ⟨k*s.d,-p*s.y,p*s.x,k*(s.u+s.x),k*(s.v+s.y)⟩

def series (p q : ℤ) : ℕ → State
  | 0 => init
  | n+1 => step p q (series p q n) n

def quantize (s : State) (S : ℤ) : ℤ × ℤ := (s.u*S / s.d,s.v*S / s.d)

def dirRad (p q S : ℤ) : ℤ × ℤ := quantize (series p q 44) S

def piNum : ℤ := 3141592653589793238

def piDen : ℤ := 1000000000000000000

def dir (p q S : ℤ) : ℤ × ℤ := dirRad (p*piNum) (q*piDen) S

end Disk13.Trig
namespace Disk13.Fast
abbrev S : ℤ := 1000000

abbrev V := ℤ × ℤ

structure Copy where
  x : ℤ
  y : ℤ
  n : ℤ
  deriving Inhabited

@[inline] def step (w : Copy) (ex ey b d m : ℤ) : ℤ :=
  let dot := w.x*ex + w.y*ey
  let cross := w.x*ey - w.y*ex
  let err := 8*S + 2*b*b + (cross.natAbs * b + S-1)/S
  let upper := dot + err
  if w.n - 2*(dot - err) < -2*S*d then -1
  else
    let den := 2*(upper + S*d)
    if den ≤ 0 then m
    else
      let num := w.n - den - d*d
      if num ≤ 0 then 0
      else if num*S ≥ m*den then m
      else
        let z := num*S / den
        min m (z+z*z/(2*S))

@[inline] def signmul (x y : ℤ) : ℕ × ℕ :=
  let z := x.natAbs * y.natAbs
  if decide (x < 0) == decide (y < 0) then (z,0) else (0,z)

@[inline] def stepNN (w : Copy) (ex ey b d m : ℤ) : ℤ :=
  let X := signmul w.x ex
  let Y := signmul w.y ey
  let U := signmul w.x ey
  let V := signmul w.y ex
  let dotP := X.1 + Y.1
  let dotN := X.2 + Y.2
  let cp := U.1 + V.2
  let cn := U.2 + V.1
  let cross := (cp-cn)+(cn-cp)
  let b := b.toNat
  let d := d.toNat
  let m := m.toNat
  let s := 1000000
  let n := w.n.toNat
  let err := 8*s + 2*b*b + (cross*b + (s-1))/s
  if n+2*(dotN + err + s*d) < 2*dotP then -1
  else
    let den := 2*(dotP + err + s*d - dotN)
    if den = 0 then m
    else
      let num := n - (den + d*d)
      if num = 0 then 0
      else if num*s ≥ m*den then m
      else
        let z := num*s / den
        ↑(min m (z+z*z/(2*s)))

@[inline] def stepN (w : Copy) (ex ey b d m : ℤ) : ℤ :=
  if w.n < 0 ∨ b < 0 ∨ d < 0 ∨ m < 0 then step w ex ey b d m
  else stepNN w ex ey b d m

@[inline] def muldiv (r v : ℤ) : ℤ :=
  if r < 0 ∨ v < 0 then r*v/10000000000 else ↑(r.toNat*v.toNat/10000000000)

@[inline] def quick (x y : ℤ) : V :=
  let u := x.toNat
  let w := y.toNat
  if 5*w ≤ 3*u then (x,y) else
    let a := (1000000*u + 1732051*w)/2000000
    let p := 1732051*u
    let q := 1000000*w
    let b := if q ≤ p then (p-q)/2000000 else (q-p+1999999)/2000000
    (↑(min a (2000000-a)),↑b)

def candidate (x y : ℤ) (j : ℤ × ℤ) : Copy :=
  let u := x + (2*j.1+j.2)*S
  let v := y + j.2*1732051
  ⟨u,v,u*u+v*v⟩

def indices : List (ℤ × ℤ) := [-1,0,1].flatMap fun b =>
  [-2,-1,0,1,2].map fun a => (a,b)

def copies (x y : ℤ) : List Copy :=
  ((indices.map (candidate x y)).filter (fun w => decide (w.n ≤ 2320000*2320000))).mergeSort
    (fun a b => decide (a.n ≤ b.n))

def inside (x y : ℤ) : Bool := decide ((max x (-x)) ≤ 1001000 ∧ (max y (-y)) ≤ 868000)

@[inline] def loCap (x y b : ℤ) : ℤ :=
  let u := max 0 ((max y (-y)) - (b+3))
  let d := x + (b+3)
  min S (u*u*S / (2*d*d))

@[inline] def hiPrice (x y b : ℤ) : ℤ :=
  let u := (max y (-y)) + (b+3)
  let d := x - (b+3)
  let q := 2*d*d
  min 20000 ((u*u*S + q - 1) / q)

@[inline] def total (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  n.fold (fun i _ acc => acc + f i) 0

@[inline] def allN (n : ℕ) (f : ℕ → Bool) : Bool :=
  n.all fun i _ => f i

@[inline] def memo {α : Type _} (n : ℕ) (f : ℕ → α) : Array α :=
  Array.ofFn (fun i : Fin n => f i.val)

def bisect (test : ℤ → ℤ → Bool) (a b : ℤ) : ℕ → Bool
  | 0 => test a b
  | k+1 =>
    if test a b then true else
    let m := (a+b)/2
    decide (a < m ∧ m < b) && bisect test a m k && bisect test m b k

@[inline] def cover (_a _d : ℤ) (n : ℕ) (test : ℕ → Bool) : Bool := allN n test

@[inline] def fold (x y : ℤ) : V :=
  let j := (y + 866025) / 1732051
  let z := (x-j*S).natAbs % 2000000
  (↑(min z (2000000-z)), ↑(y-j*1732051).natAbs)

@[inline] def rounded (x : ℤ) : ℤ := (x+250)/500

structure Ray where
  x : ℤ
  y : ℤ
  b : ℤ
  p : ℤ
  m : ℤ
  deriving Inhabited

def sweep (r : Ray) (d : ℤ) : List Copy → ℤ → ℤ
  | [], m => m
  | w::ws, m =>
    let z := stepN w r.x r.y r.b d m
    if z < 0 then -1 else sweep r d ws z

@[inline] def value (r : Ray) (cs : List Copy) (d : ℤ) : ℤ :=
  let m := sweep r (d+1) cs r.m
  if m<0 then 0 else max (12*(r.p-m)) (r.p-m)

def ray (n k i : ℕ) : Ray :=
  let q : ℤ := 6*n
  let p : ℤ := 2*i+1-(n:ℤ)
  let t := Trig.dir p q S
  let e := Trig.dir (p-2*(k:ℤ)*n) q S
  let b := (3141593+q-1)/q
  ⟨e.1,e.2,b,hiPrice t.1 t.2 b,loCap t.1 t.2 b⟩

abbrev Rows := Array (Array Ray)

def rays (n : ℕ) : Rows := memo 6 fun k => memo n (ray n k)

def portion (s : Rows) (n k : ℕ) (d : ℤ) (cs : List Copy) (i : ℕ) : ℤ :=
  let raylist := s[k]!
  total n fun j => value raylist[i*n+j]! cs d

def subtotal (coarse fine : Rows) (n m k : ℕ) (d : ℤ) (cs : List Copy) : ℤ :=
  let raylist := coarse[k]!
  total n fun i =>
    let a := raylist[i]!
    if sweep a (d+1) cs a.m < 0 then 0 else portion fine m k d cs i

def evalFan (coarse fine : Rows) (n m : ℕ) (d x y : ℤ) : ℤ :=
  let cs := copies x y
  let v := total 6 fun k => subtotal coarse fine n m k d cs
  let den : ℤ := 36*n*m*1000000
  (v * (if 0 ≤ v then 3141593 else 3141592) * 100 + den - 1) / den



def pmemo {α : Type} [Inhabited α] (n : ℕ) (f : ℕ → α) : Array α :=
  let jobs := memo n fun i => Task.spawn (fun _ => f i)
  memo n fun i => jobs[i]!.get

def pAll (n : ℕ) (f : ℕ → Bool) : Bool :=
  let answers := pmemo n f
  allN n fun i => answers[i]!



def direction (n i : ℕ) : V := Trig.dir (2*(i:ℤ)+1) (12*(n:ℤ)) 10000000000
def dirs (n : ℕ) := memo n (direction n)
@[inline] def input (r : ℤ) (v : V) := fold (muldiv r v.1) (muldiv r v.2)

def ok (n : ℕ) (u : ℤ) (g : V → ℤ) (r : ℤ) (ds : Array V) : Bool :=
  decide (total n (fun i => g (input r ds[i]!)) ≤ u*n)

def disp (n : ℕ) (a b r d : ℤ) : Bool :=
  let h := max (r-a) (b-r)
  decide (0≤a ∧ a≤r ∧ r≤b ∧ b≤48000000 ∧ 0<n ∧ 0≤d ∧ d≤1992 ∧
          (12*(n:ℤ)*h*10000)^2+(b*31416)^2 ≤ (12*(n:ℤ)*d*10000)^2)


abbrev Table := Array (Array ℤ)
def table (n m : ℕ) (e : ℤ) : Table :=
  let c := rays n
  let f := rays (n*m)
  pmemo 2001 fun i => memo ((3*i+4)/5+1) fun j => evalFan c f n m e (500*i) (500*j)

@[inline] def look (tab : Table) (v : V) : ℤ :=
  let w := quick v.1 v.2
  (tab[(rounded w.1).toNat]!)[(rounded w.2).toNat]!



def localTest (n m : ℕ) (c f : Rows) (a b u : ℤ) : Bool :=
  let r := (a+b)/2
  let h := b-r
  let w := min h (r/24)
  let N := ((b*2618 + 10000*w-1)/(10000*w)).toNat
  let d := (1415*h+999)/1000
  disp N a b r d && ok N u (fun v => evalFan c f n m (d+8) v.1 v.2) r (dirs N)

def localAt (n : ℕ) : ℤ → ℤ → ℤ → Bool :=
  localTest n 10 (rays n) (rays (n*10))

def adaptive (a b u : ℤ) : Bool :=
  let h := b-(a+b)/2
  if 400 ≤ h then localAt 80 a b u
  else if 150 ≤ h then localAt 120 a b u
  else if 70 ≤ h then localAt 160 a b u
  else localAt 240 a b u

def region (a : ℤ) (n : ℕ) (u : ℤ) : Bool :=
  pAll n fun i =>
    let l := a+(i:ℤ)*1000
    bisect (fun x y => adaptive x y u) l (l+1000) 8



def block (tab : Table) (N count : ℕ) (a : ℤ) : Bool :=
  let ds := dirs N
  allN count fun i =>
    let l := a+(i:ℤ)*800
    disp N l (l+800) (l+400) 566 && ok N 240000 (look tab) (l+400) ds

def ordinary (n m : ℕ) : Bool :=
  let t := table n m 930
  block t 655 1225 20000 && block t 1310 1175 1000000 && block t 1965 1175 2060000 &&
    pAll 45 (fun i => block t (655*(i+4)) 1250 (((i:ℤ)+3)*S))


end Disk13.Fast
