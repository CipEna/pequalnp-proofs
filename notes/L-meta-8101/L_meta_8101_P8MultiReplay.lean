import Lean.Replay
import Lean.Util.Path
open Lean
unsafe def main (args : List String) : IO UInt32 := do
  let base :: file :: [] := args | throw (IO.userError "expected base module and topologically closed module list")
  initSearchPath (← findSysroot)
  let names := ((← IO.FS.readFile file).splitOn "\n").filter (!·.isEmpty)
  Lean.withImportModules ((base.splitOn ",").map fun s => {module:=s.toName}).toArray {} fun env => do
    let mut consts := {}
    let mut duplicate : Nat := 0
    let mut n : Nat := 0
    let mut keep := #[]
    for m in names do
      let p ← findOLean m.toName
      let parts ← readModuleDataParts #[p]
      if h : parts.size=1 then
        let (md,reg) := parts[0]
        keep := keep.push reg
        for name in md.constNames, ci in md.constants do
          let old := (consts[name]?).orElse fun _ => env.find? name
          if let some prior := old then
            duplicate := duplicate+1
            if prior == ci then
              IO.println s!"Identical compiled declaration from another module verified: {name}, {m}."
            else
              match ci,prior with
              | .thmInfo th,.thmInfo prev =>
                unless th.type == prev.type && th.levelParams == prev.levelParams do
                  throw (IO.userError s!"different type at repeated theorem {name}, {m}")
                let fresh := Name.str (Name.str m.toName "ReplaySiblingCopy") name.toString
                if env.contains fresh || consts.contains fresh then throw (IO.userError s!"name collision {fresh}")
                consts := consts.insert fresh (.thmInfo {th with name:=fresh})
                IO.println s!"Checking alternate proof of exactly the same theorem type: {name}, {m}."
              | _,_ => throw (IO.userError s!"different non-theorem declarations named {name}, {m}")
          else
            consts := consts.insert name ci
          n := n+1
      else throw (IO.userError s!"unexpected module parts in {m}")
    IO.println s!"Replaying {n} new constants from {names.length} modules over {base}."
    let checked ← env.toKernelEnv.replay consts
    let mut safe : Nat := 0
    let mut omitted : Nat := 0
    for (key,ci) in consts do
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"Compiler-only helper omitted by the pinned kernel replay API: {key}"
        omitted := omitted+1
      else
        if (checked.find? key).isNone then throw (IO.userError s!"missing logical declaration {key}")
        safe := safe+1
    IO.println s!"Kernel accepted all {safe} logical declarations from {names.length} modules; {omitted} compiler-only helpers. Shared declarations compared: {duplicate}. Retained {keep.size} input regions."
    return 0
