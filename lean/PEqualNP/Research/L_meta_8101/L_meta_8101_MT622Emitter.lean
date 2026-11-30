import PEqualNP.Research.L_meta_8101.L_meta_8101_MT622TraceInput
open Lean Elab Command
namespace Cached8101.MT622Emitter
private def nm (s : String) : Name := Name.str `Cached8101.MT622Trace s
private def con (s : String) := mkConst (nm s)
private def ref (depth level : Nat) := mkBVar (depth - 1 - level)
private def atom (d : Nat) (n : Nat) := mkApp (ref d 0) (mkNatLit n)
private def lit (d : Nat) (t : Int) := if t < 0 then mkApp (mkConst ``Not) (atom d t.natAbs) else atom d t.natAbs
private def clause (d : Nat) (ts : Array Int) : Expr :=
  if ts.isEmpty then mkConst ``False else
    (ts.extract 0 (ts.size-1)).foldr (fun t p => mkApp2 (mkConst ``Or) (lit d t) p) (lit d ts.back!)
private def vty := Expr.forallE .anonymous (mkConst ``Nat) (mkSort .zero) .default
private def emit (line : Array Int) : CommandElabM Unit := do
  let id := line[0]!.natAbs
  let xs := (line.extract 1 line.size).takeWhile (· != 0)
  let mut off := 2 + xs.size
  let mut d := if xs.isEmpty then 2 else 3
  let mut known : Std.HashMap Int Nat := {}
  let mut defs : Array (Expr × Expr) := #[]
  for k in [:xs.size] do
    let t := xs[k]!
    let head := con ("neg" ++ toString xs.size ++ "x" ++ toString k)
    let no := mkApp (mkAppN head (xs.map (lit d))) (ref d 2)
    let pf := if t < 0 then mkApp2 (mkConst ``Classical.byContradiction) (atom d t.natAbs) no else no
    known := known.insert (-t) d
    defs := defs.push (lit d (-t),pf)
    d := d+1
  let mut body := mkConst ``False
  while off < line.size do
    let j := line[off]!.natAbs
    let t := line[off+1]!
    let k := line[off+2]!.natAbs
    let ys := line.extract (off+3) (off+3+k)
    off := off+3+k
    let pos := (ys.toList.idxOf t)
    let head := con ("u" ++ toString k ++ "x" ++ toString pos)
    let fact := mkApp2 (con ((if j ≤ 11069 then "i" else "d") ++ toString j)) (ref d 0) (ref d 1)
    let mut pf := mkApp (mkAppN head (ys.map (lit d))) fact
    for s in ys do
      if s != t then
        let some lev := known.get? (-s) | throwError "missing propagation reason in clause {id}"
        let arg := ref d lev
        let arg := if s < 0 then mkApp2 (con "neg2") (atom d s.natAbs) arg else arg
        pf := mkApp pf arg
    if t == 0 then body := pf else
      known := known.insert t d
      defs := defs.push (lit d t,pf)
      d := d+1
  for (ty,val) in defs.reverse do
    body := Expr.letE `step ty val body false
  let goal := clause 2 xs
  unless xs.isEmpty do
    body := mkApp2 (mkConst ``Classical.byContradiction) goal (.lam `reject (mkApp (mkConst ``Not) goal) body .default)
  let hyp := mkApp (con "Inputs") (mkBVar 0)
  let ty := Expr.forallE `v vty (.forallE `h hyp goal .default) .default
  let pf := Expr.lam `v vty (.lam `h hyp body .default) .default
  liftCoreM <| addDecl (.thmDecl {name := nm ("d" ++ toString id),levelParams := [],type := ty,value := pf})
elab "mt622Block" s:str : command => do
  for line in s.getString.splitOn "\n" do
    emit ((line.splitOn " ").toArray.map String.toInt!)
end Cached8101.MT622Emitter

