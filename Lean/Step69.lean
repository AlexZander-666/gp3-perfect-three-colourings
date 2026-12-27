import Spec69
namespace GP
def valid (r : C → Nat) (l b x : C) : Bool :=
  (r 0 == cnt l b x 0) && (r 1 == cnt l b x 1) && (r 2 == cnt l b x 2)
def pick (r : C → Nat) (l b : C) : Option C :=
  if valid r l b 0 then some 0 else if valid r l b 1 then some 1
  else if valid r l b 2 then some 2 else none
def step (m : Mat) (s : St) : Option St :=
  match pick (m s.a) s.l s.b with
  | none => none
  | some x => match pick (m s.b) s.u s.a with
    | none => none
    | some q => some ⟨s.a,x,s.v,s.w,s.b,s.y,s.z,q⟩
def test (m : Mat) (vs : List Block) (s : St) : Nat → St → Bool
  | 0, _ => vs.any (fun v => decide (s = state (spell v) 0))
  | k+1, t => match step m t with
    | none => true
    | some u => test m vs s k u
def tri (f : C → Bool) : Bool := f 0 && f 1 && f 2
def check (m : Mat) (vs : List Block) : Bool :=
  tri fun l => tri fun a => tri fun u => tri fun v =>
  tri fun w => tri fun b => tri fun y => tri fun z =>
    let s := St.mk l a u v w b y z
    test m vs s 13 s
end GP
