import PEqualNP.Defs
open Lean Elab Command
namespace Cached8101.UnitCompiler
private def ref (d k : Nat) := mkBVar (d-1-k)
private def atom (d n : Nat) := mkApp (ref d 0) (mkNatLit n)
private def lit (d : Nat) (t : Int) := if t<0 then mkApp (mkConst ``Not) (atom d t.natAbs) else atom d t.natAbs
private def emit (ns : Name) (maxOrig j : Nat) (xs : Array Int) (t : Int) : CommandElabM Unit := do
  let con (s : String) := mkConst (Name.str ns s)
  let args := xs.filter (· != t)
  let d := 2+args.size
  let pos := xs.toList.idxOf t
  let u := con ("u"++toString xs.size++"x"++toString pos)
  let base := con ((if j≤maxOrig then "i" else "d")++toString j)
  let mut pf := mkApp (mkAppN u (xs.map (lit d))) (mkApp2 base (ref d 0) (ref d 1))
  for k in [:args.size] do
    let x := args[k]!
    let b := ref d (k+2)
    pf := mkApp pf (if x<0 then mkApp2 (con "neg2") (atom d x.natAbs) b else b)
  let mut ty := if t==0 then mkConst ``False else lit d t
  for i in [:args.size] do
    let k := args.size-1-i
    let arg := lit (k+2) (-args[k]!)
    ty := Expr.forallE `x arg ty .default
    pf := Expr.lam `x arg pf .default
  let hyp := mkApp (con "Inputs") (mkBVar 0)
  let vty := Expr.forallE .anonymous (mkConst ``Nat) (mkSort .zero) .default
  ty := Expr.forallE `v vty (.forallE `h hyp ty .default) .default
  pf := Expr.lam `v vty (.lam `h hyp pf .default) .default
  let tag := if t<0 then "n"++toString t.natAbs else toString t.natAbs
  let name := Name.str ns ("q"++toString j++"x"++tag)
  liftCoreM <| addDecl (.thmDecl {name,levelParams:=[],type:=ty,value:=pf})
elab "p7Rules" p:str m:num s:str : command => do
  let ns := Name.str `Cached8101 (p.getString++"Trace")
  for row in s.getString.splitOn "\n" do
    let vals := (row.splitOn " ").toArray.map String.toInt!
    let k := vals[1]!.natAbs
    let xs := vals.extract 2 (k+2)
    for t in vals.extract (k+2) vals.size do emit ns m.getNat vals[0]!.natAbs xs t
end Cached8101.UnitCompiler
